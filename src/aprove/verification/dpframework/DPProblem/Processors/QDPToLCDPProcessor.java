package aprove.verification.dpframework.DPProblem.Processors;

import immutables.ImmutableCreator;
import immutables.ImmutableMap;
import immutables.ImmutableSet;

import java.util.ArrayList;
import java.util.Collection;
import java.util.Collections;
import java.util.Iterator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;
import java.util.stream.Collectors;

import aprove.Globals;
import aprove.prooftree.Export.Utility.Export_Util;
import aprove.strategies.Abortions.Abortion;
import aprove.strategies.Abortions.AbortionException;
import aprove.strategies.Annotations.ParamsViaArgumentObject;
import aprove.verification.complexity.LowerBounds.Types.FunctionSymbolSimpleType;
import aprove.verification.complexity.LowerBounds.Types.TrsTypes;
import aprove.verification.complexity.LowerBounds.Types.Type;
import aprove.verification.complexity.LowerBounds.Types.TypeInference;
import aprove.verification.complexity.LowerBounds.Util.PFHelper;
import aprove.verification.dpframework.Result;
import aprove.verification.dpframework.ResultFactory;
import aprove.verification.dpframework.BasicStructures.CollectionUtils;
import aprove.verification.dpframework.BasicStructures.Position;
import aprove.verification.dpframework.BasicStructures.QTermSet;
import aprove.verification.dpframework.BasicStructures.Rule;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.dpframework.DPProblem.QDPProblem;
import aprove.verification.dpframework.DPProblem.QDPProof;
import aprove.verification.dpframework.DPProblem.tolctrs.TermCompToolCaller;
import aprove.verification.dpframework.DPProblem.tolctrs.NestedRecursionChecker;
import aprove.verification.dpframework.DPProblem.tolctrs.QuasiReducibilityChecker;
import aprove.verification.dpframework.DPProblem.tolctrs.TheorySymbolEncodingDetector;
import aprove.verification.dpframework.TRSProblem.QTRSProblem;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.BasicStructures.Variable;
import aprove.verification.oldframework.Logic.YNM;
import aprove.verification.oldframework.Logic.YNMImplication;
import aprove.verification.oldframework.Utility.FreshNameGenerator;
import aprove.verification.oldframework.Utility.VerbosityLevel;
import aprove.verification.oldframework.Utility.GenericStructures.CollectionMap;

/**
 * Tries to transform a QDP problem into an LCTRS DP Problem over the Ints
 * theory and to prove its (non-)termination using an external tool. The
 * result carries over to the original problem.
 *<p>
 * Thus, this processor provides a re-encoding of Boolean logic and arithmetic
 * on natural numbers from theory-unaware classic TRSs to LCTRSs, which have
 * built-in support for these features.
 */
public class QDPToLCDPProcessor extends QDPProblemProcessor {

    private static final List<String> EXTERNAL_ARI_TOOL_CALL = List.of("crest-sn");
    private static final TRSVariable VAR0 = TRSTerm.createVariable("x0");
    private static final TRSVariable VAR1 = TRSTerm.createVariable("x1");
    private static final String VAR_PREFIX = "x";
    // witness constant prefix
    private static final String WITNESS_PREFIX = "w"; // does not clash with Ints

    // Observation: no Ints symbol start with "F", so renaming function symbols
    // "f" -> "Ff" should suffice
    private static final String USER_DEFINED_FUNCTION_PREFIX = "F";

    private static final Type LCTRS_BOOL = new Type("Bool");
    private static final Type LCTRS_INT = new Type("Int");

    private static final TRSFunctionApplication ZERO_TERM = TRSTerm.createFunctionApplication(FunctionSymbol.create("0", 0));
    private static final TRSFunctionApplication ONE_TERM = TRSTerm.createFunctionApplication(FunctionSymbol.create("1", 0));
    private static final TRSFunctionApplication TRUE_TERM = TRSTerm.createFunctionApplication(FunctionSymbol.create("true", 0));
    private static final TRSFunctionApplication FALSE_TERM = TRSTerm.createFunctionApplication(FunctionSymbol.create("false", 0));
    private static final int LOCAL_CONFLUENCE_TEST_DEPTH = 2;

    private final int externalTimeout;
    private final boolean allowNestedRecursion;

    @ParamsViaArgumentObject
    public QDPToLCDPProcessor(Arguments arguments) {
        this.externalTimeout = arguments.externalTimeout;
        this.allowNestedRecursion = arguments.allowNestedRecursion;
    }

    @Override
    public boolean isQDPApplicable(QDPProblem qdp) {
        Set<FunctionSymbol> tupleSymbols = CollectionUtils.getTupleSymbols(qdp.getP(), qdp.getR());
        if (tupleSymbols == null) {
            return false;
        }
        // don't work on qdp if Q contains tuple symbols
        if (! Collections.disjoint(tupleSymbols, qdp.getQ().getSignature())) {
            return false;
        }
        // if R has a rule f(...) -> r such that r = ... g(... h(...) ...) ...
        // for defined symbols g and h that may call (or be) f, possibly
        // transitively, the output obligation R may lead to the DPs of the
        // current obligation and we may not make any progress
        QTRSProblem qtrs = qdp.getRwithQ();
        if (! this.allowNestedRecursion && NestedRecursionChecker.hasNestedRecursion(qtrs)) {
            return false;
        }
        return true;
    }

    @Override
    protected Result processQDPProblem(QDPProblem qdp, Abortion aborter) throws AbortionException {
        
        // PART I. Activate all flags, including groundness and sortedness.
        // (1) Check that MNOC succeeds.
        boolean locallyConfluentAndNonOverlapping = checkMNOC(qdp, aborter);
        if (! locallyConfluentAndNonOverlapping) {
            if (Globals.DEBUG_FUHS) {
                IO.println("MNOC says no!");
            }
            return ResultFactory.unsuccessful("Non-overlappingness and local-confluence check failed!");
        }
        aborter.checkAbortion();
        // (1') Now is a good time to rename the function symbols to avoid accidental clashes
        //      with predefined functions!
        QDPProblem newQDP = replaceAllFunctionSymbols(qdp);
        aborter.checkAbortion();
        // (2) Infer types for newQDP.
        TrsTypes typeInfo = inferTypes(newQDP);
        aborter.checkAbortion();
        if (Globals.DEBUG_FUHS) {
            IO.println(typeInfo);
        }
        // (3) What are candidates for Nats/Bool?
        Set<FunctionSymbol> constructors = getConstructors(newQDP);
        CollectionMap<Type, FunctionSymbol> sortToConstructors = typeInfo.group(constructors);
        FreshNameGenerator fridge = prepareFNG(qdp);
        // we add extra witness constants for sorts that could be empty
        // otherwise; candidates for Nats and Bools are not affected as
        // they have constants from the outset
        Map<FunctionSymbol, FunctionSymbolSimpleType> witnessConstants
                = this.addWitnessConstantToEmptyArgumentTypes(newQDP,
            typeInfo, sortToConstructors, fridge);
        List<TheoryTypeGuess> theoryTypeGuesses = this.guessTheoryTypes(sortToConstructors, typeInfo);
        for (TheoryTypeGuess theoryTypeGuess : theoryTypeGuesses) {
            aborter.checkAbortion();
            // (4) Check partial quasi-reducibility for this theory-type guess
            if (! isProvablyPartiallyQuasiReducible(newQDP.getRwithQ(), theoryTypeGuess,
                    typeInfo, sortToConstructors, aborter)) {
                continue; // better luck with the next PredefinedTypeGuess
            }
            aborter.checkAbortion();
            // (5) What are candidates for theory symbols?
            Map<FunctionSymbol, TheorySymbol> inputToTheorySymbols =
                    TheorySymbolEncodingDetector.guessTheorySymbols(newQDP, typeInfo,
                        sortToConstructors, theoryTypeGuess.bool(), theoryTypeGuess.nat());
            aborter.checkAbortion();

            if (Globals.DEBUG_FUHS) {
                IO.println(inputToTheorySymbols);
            }
            // (6) translate, dropping non-admissible DPs and rules
            IntLCDPProblem translatedProblem = translate(newQDP, typeInfo,
                theoryTypeGuess, inputToTheorySymbols, witnessConstants, fridge);

            aborter.checkAbortion();
            // (7) invoke external tool (e.g., crest-sn); check its answer
            List<String> externalToolCall = prepareExternalToolCall();
            List<String> externalResponse = callExternalTool(translatedProblem,
                externalToolCall, aborter);
            // (8) what does the external tool say?
            YNM responseYNM = extractResult(externalResponse);
            if (Globals.DEBUG_FUHS) {
                for (String line : externalResponse) {
                    IO.println(line);
                }
            }
            if (! YNM.YES.equals(responseYNM)) {
                continue; // better luck next time
            }
            // still here -- answer was YES: hooray!

            // we have to return R as the result problem because we need
            // to ensure its termination for PART I to enable all flags
            QTRSProblem qtrs = qdp.getRwithQ().createTermination();
            QDPToLCDPProof proof = new QDPToLCDPProof(qdp, typeInfo,
                theoryTypeGuess, inputToTheorySymbols, translatedProblem,
                externalToolCall, externalResponse, qtrs);
            Result result = ResultFactory.proved(qtrs, YNMImplication.EQUIVALENT, proof);
            return result;
        }
        // none of the candidates worked out
        return ResultFactory.unsuccessful();
    }

    /**
     * Sets up and returns a FreshNameGenerator for this processor.
     *
     * @param qdp the input QDP problem
     * @return a suitably prepared FreshNameGenerator
     */
    private FreshNameGenerator prepareFNG(QDPProblem qdp) {
        FreshNameGenerator fridge = new FreshNameGenerator(FreshNameGenerator.APPEND_NUMBERS);
        for (FunctionSymbol f : qdp.getSignature()) {
            fridge.lockName(f.getName());
        }
        for (Variable v : CollectionUtils.getVariables(qdp.getP())) {
            fridge.lockName(v.getName());
        }
        for (Variable v : CollectionUtils.getVariables(qdp.getR())) {
            fridge.lockName(v.getName());
        }
        for (TheorySymbol sym : TheorySymbol.values()) {
            fridge.lockName(sym.getTheoryTerm().getRootSymbol().getName());
        }
        return fridge;
    }

    /**
     * Produces witness terms for each type that occurs as an argument type
     * but has no constructors. The witness terms are registered in typeInfo
     * and sortToConstructors as a side effect.
     *
     * @param qdp
     * @param typeInfo
     * @param sortToConstructors 
     * @param fridge 
     * @return a map of witness constants for argument sorts that so far had no
     *  constants to their sorts
     */
    private Map<FunctionSymbol, FunctionSymbolSimpleType>
            addWitnessConstantToEmptyArgumentTypes(QDPProblem qdp,
                TrsTypes typeInfo, CollectionMap<Type, FunctionSymbol> sortToConstructors,
                FreshNameGenerator fridge) {
        Set<Type> uninhabitedArgumentTypes = new LinkedHashSet<>();
        for (Type type : typeInfo) {
            Collection<FunctionSymbol> constructors = sortToConstructors.get(type);
            boolean foundConstant = false;
            if (constructors != null) {
                for (FunctionSymbol c : constructors) {
                    if (c.getArity() == 0) {
                        foundConstant = true;
                        break;
                    }
                }
            }
            if (! foundConstant) {
                uninhabitedArgumentTypes.add(type);
            }
            // the extra constant does not destroy partial quasi-reducibility
            // as both Bool and Nats have constants, and functions on other
            // types do not need to be quasi-reducible
        }
        // some of the types in uninhabitedArgumentTypes are not argument types
        // and need no witnesses (e.g., types of DP root symbols)
        uninhabitedArgumentTypes.retainAll(typeInfo.getAllArgumentTypes());
        // For the remaining types, we need to make sure that witnesses exist.
        // The easiest way to do so is by introducing fresh constants.
        Map<FunctionSymbol, FunctionSymbolSimpleType> result = new LinkedHashMap<>();
        // register the new witness term everywhere
        for (Type type : uninhabitedArgumentTypes) {
            String proposedName = WITNESS_PREFIX + type;
            String chosenName = fridge.getFreshName(proposedName, false);
            FunctionSymbol witnessSym = FunctionSymbol.create(chosenName, 0);
            FunctionSymbolSimpleType witnessDecl = new FunctionSymbolSimpleType(type); 
            result.put(witnessSym, witnessDecl);
            typeInfo.declare(witnessSym, witnessDecl);
            sortToConstructors.add(type, witnessSym);
        }
        return result;
    }

    /**
     * Returns a version of qdp where all function symbols have been renamed to
     * avoid clashes with theory symbols from the Ints theory used by LCTRSs.
     *
     * @param qdp an arbitrary QDPProblem, non-null
     * @return a version of qdp where all function symbols have been renamed to
     *  avoid clashes with theory symbols from the Ints theory used by LCTRSs
     */
    private QDPProblem replaceAllFunctionSymbols(QDPProblem qdp) {
        Map<FunctionSymbol, FunctionSymbol> renaming = prepareRenaming(qdp);
        Set<Rule> newP = new LinkedHashSet<>();
        // rename P
        for (Rule rule : qdp.getP()) {
            newP.add(rule.replaceAllFunctionSymbols(renaming));
        }
        // rename R
        Set<Rule> newR = new LinkedHashSet<>();
        for (Rule rule : qdp.getR()) {
            newR.add(rule.replaceAllFunctionSymbols(renaming));
        }
        // rename Q
        List<TRSFunctionApplication> newQ = new ArrayList<>(); // no duplicates expected
        for (TRSFunctionApplication qTerm : qdp.getQ().getTerms()) {
            newQ.add((TRSFunctionApplication) qTerm.replaceAllFunctionSymbols(renaming));
        }
        QTRSProblem newQTRS = QTRSProblem.create(ImmutableCreator.create(newR), new QTermSet(newQ));
        QDPProblem newQDP = QDPProblem.create(newP, newQTRS, qdp.getMinimal());
        return newQDP;
    }

    /**
     * Renames function symbols in qdp to be clash-free wrt the predefined
     * symbols of the Ints theory
     *
     * @param qdp the QDPProblem whose symbols we want to rename
     * @return a renaming of function symbols in qdp where all function symbols
     *  are mapped to function symbols that are clash-free with the Ints theory
     *  used by LCTRSs
     */
    private Map<FunctionSymbol, FunctionSymbol> prepareRenaming(QDPProblem qdp) {
        Set<FunctionSymbol> oldSyms = qdp.getSignature();
        // prepare renaming ...
        Map<FunctionSymbol, FunctionSymbol> renaming = new LinkedHashMap<>();
        for (FunctionSymbol oldSym : oldSyms) {
            FunctionSymbol newSym = FunctionSymbol.create(USER_DEFINED_FUNCTION_PREFIX
                + oldSym.getName(), oldSym.getArity());
            renaming.put(oldSym, newSym);
        }
        return renaming;
    }

    /**
     * Analyzes output of a termCOMP-compliant termination analysis tool
     * and returns whether a proof of termination, a proof of
     * non-termination, or no proof was found.
     *
     * @param externalResponse the output of the external termination tool
     *  for LCTRS DP problems
     * @return whether the external tool proved termination, disproved
     *  termination, or provided an inconclusive answer
     */
    private YNM extractResult(List<String> externalResponse) {
        if (externalResponse == null || externalResponse.isEmpty()) {
            return YNM.MAYBE;
        }
        String firstLine = externalResponse.getFirst();
        switch (firstLine) {
            case "YES": return YNM.YES;
            case "NO": return YNM.NO;
            default: return YNM.MAYBE;
        }
    }

    /**
     * Calls an external termination analysis tool for LCTRS DP Problems on
     * and returns the lines that it printed to stdout.
     *
     * @param intLCDPProblem to be solved
     * @param callWithArgs the call to the external tool with its arguments
     * @param aborter
     * @return the external tool's printout to stdout
     */
    private List<String> callExternalTool(IntLCDPProblem intLCDPProblem,
        List<String> callWithArgs, Abortion aborter) {
        String ariProblem = intLCDPProblem.toARI();
        TermCompToolCaller externalToolCaller = new TermCompToolCaller(callWithArgs);
        List<String> response = externalToolCaller.solve(ariProblem, aborter);
        return response;
    }

    /**
     * Returns the call to the external tool (without the input filename)
     * to be executed. Useful, e.g., for adding timeout information.
     *
     * @return the call to the external tool (without the input filename)
     *  to be executed
     */
    private List<String> prepareExternalToolCall() {
        List<String> callWithArgs;
        if (this.externalTimeout <= 0) {
            callWithArgs = EXTERNAL_ARI_TOOL_CALL;
        } else {
            callWithArgs = new ArrayList<>(EXTERNAL_ARI_TOOL_CALL);
            callWithArgs.add("-t");
            callWithArgs.add(Integer.toString(this.externalTimeout));
        }
        return callWithArgs;
    }

    /**
     * Translates the given QDPProblem to an IntLCDPProblem with the help
     * of the information in the parameters. No more search takes place here!
     *
     * @param qdp
     * @param types
     * @param theoryTypeGuess makes explicit what is Bool and what is Int
     * @param inputSymbolsToTheorySymbols
     * @param constructorsAndHeadSymbols
     * @param witnessConstants needed to make the occurring types in the
     *  returned IntLCDPProblem inhabited
     * @param fridge the fresh name generator for new variables
     * @return an encoding of qdp to an IntLCDPProblem using the auxiliary
     *  information in types, theoryTypeGuess, and definedToTheorySymbols
     */
    private IntLCDPProblem translate(QDPProblem qdp,
            TrsTypes types,
            TheoryTypeGuess theoryTypeGuess,
            Map<FunctionSymbol, TheorySymbol> inputSymbolsToTheorySymbols,
            Map<FunctionSymbol, FunctionSymbolSimpleType> witnessConstants,
            FreshNameGenerator fridge) {
        // for all l -> r in P \cup R, translate the rule
        Set<FunctionSymbol> definedSymbols = qdp.getRwithQ().getDefinedSymbolsOfR();
        Set<IntLCTRSRule> newP = new LinkedHashSet<>();
        Set<IntLCTRSRule> newR = new LinkedHashSet<>();
        for (Rule rule : qdp.getP()) {
            translateInto(newP, rule, types, theoryTypeGuess, definedSymbols, inputSymbolsToTheorySymbols, fridge);
        }
        for (Rule rule : qdp.getR()) {
            translateInto(newR, rule, types, theoryTypeGuess, definedSymbols, inputSymbolsToTheorySymbols, fridge);
        }
        // minimality (in this instance of the processor, many conditions always hold):
        // R left-linear wrt sorts outside {Bool, Nat}; sufficient: just left-linear
        boolean minimal = CollectionUtils.isLeftLinear(qdp.getR());
        TrsTypes newTypes = updateTypes(types, theoryTypeGuess);
        IntLCDPProblem result = new IntLCDPProblem(newP, newR, minimal, newTypes, witnessConstants);
        if (Globals.DEBUG_FUHS) {
            IO.println(result.toARI());
        }
        return result;
    }

    /**
     * Generates a clash-free LCTRS typing from the original TRS typing.
     * Also takes care of introducing Bool and Int where appropriate.
     * 
     * @param types
     * @param theoryTypeGuess
     * @return a clash-free LCTRS typing from the original TRS typing
     */
    private TrsTypes updateTypes(TrsTypes types, TheoryTypeGuess theoryTypeGuess) {
        final String PREFIX = "ty_";
        // make a type renaming that maps to Bool and Int
        Map<Type, Type> typeRenaming = new LinkedHashMap<>();
        for (Type type : types) {
            if (theoryTypeGuess.bool().isPresent() && theoryTypeGuess.bool().get().equals(type)) {
                typeRenaming.put(type, LCTRS_BOOL);
            } else if (theoryTypeGuess.nat().isPresent() && theoryTypeGuess.nat().get().equals(type)) {
                typeRenaming.put(type, LCTRS_INT);
            } else {
                String name = type.toString();
                name = name.replaceAll("_", "__"); // ensure injectivity
                name = name.replaceAll(":", "_");
                typeRenaming.put(type, new Type(PREFIX + name));
            }
        }
        // and apply it to types
        TrsTypes newTypes = types.rename(typeRenaming);
        return newTypes;
    }

    /**
     * Translates a single TRS rule (may also be a DP) and adds the translated
     * rule to result.
     * 
     * @param result
     * @param rule
     * @param types
     * @param theoryTypeGuess
     * @param definedSymbols
     * @param inputSymbolsToTheorySymbols
     * @param fridge
     */
    private void translateInto(Set<IntLCTRSRule> result,
            Rule rule,
            TrsTypes types,
            TheoryTypeGuess theoryTypeGuess,
            Set<FunctionSymbol> definedSymbols,
            Map<FunctionSymbol, TheorySymbol> inputSymbolsToTheorySymbols,
            FreshNameGenerator fridge) {
        // M(t) = positions of outermost proper subterms of t with sort in S_V
        TRSFunctionApplication left = rule.getLeft();
        FunctionSymbol fRoot = left.getRootSymbol();
        if (inputSymbolsToTheorySymbols.containsKey(fRoot)) {
            return; // we don't need explicit rules for theory symbols
        }

        List<Position> m = new ArrayList<>();
        collectOutermostProperSubtermOfTheoryTypePositions(m, left, types,
            theoryTypeGuess, Position.EPSILON);

        // l -> r is admissible iff all terms in l at M(l) in T(C, V)
        //     => only Bool and Nats constructors + variables for outermost occurrences
        //        of Bool and Nats subterms
        for (Position pos : m) {
            TRSTerm subterm = left.getSubterm(pos);
            Set<FunctionSymbol> subtermSig = subterm.getFunctionSymbols();
            boolean admissible = Collections.disjoint(subtermSig, definedSymbols);
            if (! admissible) {
                return; // we don't need to translate this rule, it's not admissible!
            }
        }

        // translation of t: ⌜t⌝ = calc(h(t)); calc normalizes wrt Bool, Nats eval 
        // drop f(...) -> r if f corresponds to a theory symbol
        // for Nat variables x in l: add domain constraint x >= 0

        // at p in M(l), translate u = l|_p as (w_p, psi_p) =
        // - (u, true)         if u is a variable
        // - (⌜u⌝, true)       if u is ground
        // - (z_p, z_p = h(u)) otherwise

        // translate rule l -> r to:
        // l[w_p]_{p in M(l)}  ->  h(r)
        //  [ x >= 0 for x in Var_Nats(l) and
        //    x = x for x in Var_Bool(l) and
        //    psi_p for p in M(l) ]
        
        List<TRSVariable> boolVars = new ArrayList<>();
        List<TRSVariable> intVars = new ArrayList<>();
        List<TRSTerm> constraints = new ArrayList<>();
        ConstrainedTerm newLeft = translateLeft(left, m, types,
            inputSymbolsToTheorySymbols, fridge, boolVars, intVars);
        constraints.addAll(newLeft.constraintConjuncts());
 
        Map<TRSVariable, Type> varsToTypes = types.getVariableTypes(rule);
        for (Map.Entry<TRSVariable, Type> entry : varsToTypes.entrySet()) {
            Type varType = entry.getValue();
            if (theoryTypeGuess.bool().isPresent() && theoryTypeGuess.bool().get().equals(varType)) {
                boolVars.add(entry.getKey());
            } else if (theoryTypeGuess.nat().isPresent() && theoryTypeGuess.nat().get().equals(varType)) {
                intVars.add(entry.getKey());
            }
        }
        addDomainConstraints(constraints, boolVars, intVars);

        TRSTerm newRight = translateRight(rule.getRight(), inputSymbolsToTheorySymbols);
        result.add(new IntLCTRSRule((TRSFunctionApplication)newLeft.term(),
            newRight, constraints, boolVars, intVars));
    }

    /**
     * Adds x = x for all x in boolVars and x >= 0 for all x in intVars
     * to constraints. Includes both domain constraints and constraint
     * that a variable must be a logical variable.
     *
     * @param constraints
     * @param boolVars
     * @param intVars
     */
    private void addDomainConstraints(List<TRSTerm> constraints,
            List<TRSVariable> boolVars, List<TRSVariable> intVars) {
        for (TRSVariable variable : boolVars) {
            TRSFunctionApplication eqApp = TheorySymbol.EQ_BOOL.getTheoryTerm();
            Map<TRSVariable, TRSTerm> protoSubst = new LinkedHashMap<>();
            protoSubst.put(VAR0, variable);
            protoSubst.put(VAR1, variable);
            TRSSubstitution subst = TRSSubstitution.create(ImmutableCreator.create(protoSubst));
            TRSFunctionApplication selfEquality = eqApp.applySubstitution(subst);
            constraints.add(selfEquality);
        }
        for (TRSVariable variable : intVars) {
            TRSFunctionApplication geApp = TheorySymbol.GE.getTheoryTerm();
            Map<TRSVariable, TRSTerm> protoSubst = new LinkedHashMap<>();
            protoSubst.put(VAR0, variable);
            protoSubst.put(VAR1, ZERO_TERM);
            TRSSubstitution subst = TRSSubstitution.create(ImmutableCreator.create(protoSubst));
            TRSFunctionApplication nonNegative = geApp.applySubstitution(subst);
            constraints.add(nonNegative);
        }
    }

    /**
     * Translates the right-hand side of a rule or DP to a term.
     *
     * @param right
     * @param inputSymbolsToTheorySymbols
     * @return the result of the translation
     */
    private TRSTerm translateRight(TRSTerm right,
            Map<FunctionSymbol, TheorySymbol> inputSymbolsToTheorySymbols) {
        return this.applyTranslationHomomorphism(right, inputSymbolsToTheorySymbols);
    }

    /**
     * Translates the left-hand side of a rule or DP to a term and a set
     * of side constraints.
     *
     * @param left
     * @param m outermost positions of type Bool or Nats
     * @param types
     * @param inputSymbolsToTheorySymbols
     * @param fridge
     * @param newBoolVars new Bool variables are added here
     * @param newIntVars new Int variables from Nats are added here
     * @return the result of the translation
     */
    private ConstrainedTerm translateLeft(TRSFunctionApplication left,
            List<Position> m,
            TrsTypes types,
            Map<FunctionSymbol, TheorySymbol> inputSymbolsToTheorySymbols,
            FreshNameGenerator fridge,
            List<TRSVariable> newBoolVars,
            List<TRSVariable> newIntVars) {
        TRSTerm protoResult = left;
        List<TRSTerm> conjuncts = new ArrayList<>(); // gather side constraints
        for (Position pos : m) {
            TRSTerm subterm = protoResult.getSubterm(pos);
            TRSTerm subtermTranslation;
            if (subterm.isVariable()) {
                subtermTranslation = subterm;
            } else if (subterm.isGroundTerm()) {
                // the symbol at the root of subterm will tell us more
                TRSFunctionApplication subApp = (TRSFunctionApplication) subterm;
                FunctionSymbol subRoot = subApp.getRootSymbol();
                TheorySymbol subRootThSym = inputSymbolsToTheorySymbols.get(subRoot);
                switch (subRootThSym) { // we support only four cases at the moment
                    case TRUE, FALSE, ZERO:
                        subtermTranslation = subRootThSym.getTheoryTerm();
                        break;
                    case SUCC:
                        // by construction of Nat, subterm must have the shape
                        // s^n(0), so return n
                        int n = subterm.getDepth();
                        subtermTranslation
                            = TRSTerm.createFunctionApplication(FunctionSymbol.create(Integer.toString(n), 0));
                        break;
                    default:
                        throw new IllegalStateException("Unexpected lhs subterm " + subApp + "!");
                }
            } else {
                TRSVariable freshVar = TRSTerm.createVariable(fridge.getFreshName(VAR_PREFIX, false));
                TRSTerm translated = applyTranslationHomomorphism(subterm, inputSymbolsToTheorySymbols);
                TRSFunctionApplication subApp = (TRSFunctionApplication) subterm;
                FunctionSymbol subRoot = subApp.getRootSymbol();
                TheorySymbol subRootThSym = inputSymbolsToTheorySymbols.get(subRoot);
                TRSFunctionApplication eqApp;
                if (subRootThSym.returnsBool()) {
                    eqApp = TheorySymbol.EQ_BOOL.getTheoryTerm();
                    newBoolVars.add(freshVar);
                } else {
                    eqApp = TheorySymbol.EQ_NAT.getTheoryTerm();
                    newIntVars.add(freshVar);
                }
                
                Map<TRSVariable, TRSTerm> protoSubst = new LinkedHashMap<>();
                protoSubst.put(VAR0, freshVar);
                protoSubst.put(VAR1, translated);
                TRSSubstitution subst = TRSSubstitution.create(ImmutableCreator.create(protoSubst));
                TRSFunctionApplication sideConstraint = eqApp.applySubstitution(subst);
                conjuncts.add(sideConstraint);
                subtermTranslation = freshVar;
            }
            protoResult = protoResult.replaceAt(pos, subtermTranslation);
        }
        return new ConstrainedTerm(protoResult, conjuncts);
    }

    /**
     * Applies the translation homomorphism h and returns h(t).
     *
     * @param t
     * @param m
     * @param types
     * @param inputSymbolsToTheorySymbols
     * @return h(t)
     */
    private TRSTerm applyTranslationHomomorphism(TRSTerm t,
            Map<FunctionSymbol, TheorySymbol> inputSymbolsToTheorySymbols) {
        // homomorphism h:
        // - h(x) = x
        // - h(f(t1, ..., tn)) = f^th [x1 |-> h(t1), ..., xn |-> h(tn)] if f corresponds to a theory symbol
        // - h(f(t1, ..., tn)) = f(h(t1), ..., h(tn)) otherwise

        if (t.isVariable()) {
            return t;
        }
        TRSFunctionApplication fApp = (TRSFunctionApplication) t;
        FunctionSymbol f = fApp.getRootSymbol();
        TheorySymbol fThSym = inputSymbolsToTheorySymbols.get(f);
        // one way or another, we will need to apply the homomorphism recursively
        List<TRSTerm> argTranslation = new ArrayList<>();
        for (TRSTerm arg : fApp.getArguments()) {
            TRSTerm argTranslated = applyTranslationHomomorphism(arg, inputSymbolsToTheorySymbols);
            argTranslation.add(argTranslated);
        }
        
        // two options: f is a regular user-defined symbol or f encodes a theory symbol
        if (fThSym == null) { // regular symbol; just apply the homomorphism recursively
            return TRSTerm.createFunctionApplication(f, argTranslation);
        }
        // theory symbol; apply substitution to instantiate
        TRSFunctionApplication fThApp = fThSym.getTheoryTerm();
        Map<TRSVariable, TRSTerm> protoSubst = new LinkedHashMap<>();
        int fArity = f.getArity();
        if (fArity >= 1) {
            protoSubst.put(VAR0, argTranslation.get(0));
        }
        if (fArity >= 2) {
            protoSubst.put(VAR1, argTranslation.get(1));
        }
        if (fArity >= 3) {
            throw new IllegalStateException("Unexpected high-arity f = " + fThApp);
        }
        TRSSubstitution subst = TRSSubstitution.create(ImmutableCreator.create(protoSubst));
        TRSFunctionApplication result = fThApp.applySubstitution(subst);
        return result;
    }

    /**
     * Collects terms for the set M(fApp).
     *
     * @param positions collected positions will be added here
     * @param fApp gets smaller in recursive calls
     * @param types
     * @param theoryTypeGuess knows what is Bool and Nats
     * @param positionPrefix gets bigger in recursive calls:
     *  where are we wrt the initial term?
     */
    private void collectOutermostProperSubtermOfTheoryTypePositions(List<Position> positions,
            TRSFunctionApplication fApp,
            TrsTypes types,
            TheoryTypeGuess theoryTypeGuess,
            Position positionPrefix) {
        // in our function application, we check the argument types
        Set<Type> theoryTypes = theoryTypeGuess.getTheoryTypes();
        FunctionSymbol f = fApp.getRootSymbol();
        FunctionSymbolSimpleType fDecl = types.lookupType(f);
        List<Type> argTypes = fDecl.getArgumentTypes();
        for (int i = 0; i < argTypes.size(); i++) {
            if (theoryTypes.contains(argTypes.get(i))) {
                // found one! no recursion here
                positions.add(positionPrefix.append(i));
            } else {
                TRSTerm arg = fApp.getArgument(i);
                if (! arg.isVariable()) { // nothing to do for variables
                    TRSFunctionApplication argApp = (TRSFunctionApplication) arg;
                    Position argPos = positionPrefix.append(i);
                    collectOutermostProperSubtermOfTheoryTypePositions(positions,
                        argApp, types, theoryTypeGuess, argPos);
                }
            }
        }
    }

    /**
     * Returns whether qtrs can be proved partially quasi-reducible for the
     * given type information. Functions to Nats and Bool must have only
     * Nats and Bool as parameter types. Functions with arguments of type
     * Nats or Bool must be pattern-complete. The used implementation
     * of the check does not support non-left-linear rules. Therefore,
     * non-left-linear rules are replaced by rules where the non-left-linear
     * variables are replaced by constants of the sort (sound, but not
     * complete under-approximation).
     *
     * @param qtrs
     * @param theoryTypeGuess
     * @param types
     * @param sortToConstructors
     * @param aborter
     * @return whether qtrs is partially quasi-reducible for the given type
     *  information
     * @throws AbortionException
     */
    private boolean isProvablyPartiallyQuasiReducible(QTRSProblem qtrs,
            TheoryTypeGuess theoryTypeGuess, TrsTypes types,
            CollectionMap<Type, FunctionSymbol> sortToConstructors,
            Abortion aborter)
                    throws AbortionException {
        // Condition 1: all value types must correspond to LCTRS theory types
        Set<Type> theoryTypes = theoryTypeGuess.getTheoryTypes();
        if (! areAllValueTypesTheoryTypes(qtrs, theoryTypes, types)) {
            return false; // we currently support only Bool and Nats
        }
        aborter.checkAbortion();
        // Condition 2: rules with a value/theory result type must be
        //              pattern-complete
        ImmutableMap<FunctionSymbol, ImmutableSet<Rule>> definedSymbolsToRules = qtrs.getRuleMap();
        for (Map.Entry<FunctionSymbol, ImmutableSet<Rule>> entry : definedSymbolsToRules.entrySet()) {
            // check each defined symbol individually
            FunctionSymbol f = entry.getKey();
            FunctionSymbolSimpleType fDecl = types.lookupType(f);
            if (! theoryTypes.contains(fDecl.getReturnType())) {
                // *partial* quasi-reducibility: nothing to check
                // for f with non-theory result type
                continue; 
            }
            Set<Rule> rules = entry.getValue();
            if (! CollectionUtils.isLeftLinear(rules)) {
                rules = linearize(rules, types, sortToConstructors);
            }
            boolean isQuasiReducible =
                    QuasiReducibilityChecker.isQuasiReducible(f, rules, types, sortToConstructors);
            if (! isQuasiReducible) {
                return false;
            }
            aborter.checkAbortion();
        }
        // all defined symbols f have passed Condition 2
        return true;
    }

    /**
     * 
     * @param rules
     * @param types
     * @param sortToConstructors
     * @return a left-linear under-approximation of the given rules where
     *  non-left-linear variables are instantiated by all constants of their
     *  sort
     */
    private Set<Rule> linearize(Set<Rule> rules,
            TrsTypes types,
            CollectionMap<Type, FunctionSymbol> sortToConstructors) {
        // - for eq_bool(x, x) -> true, we can write
        //   eq_bool(false, false) -> false and eq_bool(true, true) -> true
        // - for minus(x, x) -> 0, we can write minus(0, 0) -> 0
        //   (and ignore minus(s(x'), s(x')) as left-hand side)
        Set<Rule> result = new LinkedHashSet<>();
        boolean changed = false;
        for (Rule rule : rules) {
            TRSFunctionApplication left = rule.getLeft();
            if (left.isLinear()) {
                result.add(rule);
            } else {
                // determine the type of a non-linear variable from a
                // function symbol below which it appears
                Map<TRSVariable, List<Position>> varToPositions
                    = left.getVariablePositions();
                for (Map.Entry<TRSVariable, List<Position>> entry : varToPositions.entrySet()) {
                    List<Position> positions = entry.getValue();
                    if (positions.size() <= 1) {
                        continue; // this variable is linear, move on
                    }
                    Position varPos = positions.getFirst();
                    Position fPos = varPos.shorten(1);
                    int fIndex = varPos.get(varPos.getDepth() - 1);
                    TRSFunctionApplication fApp = (TRSFunctionApplication) left.getSubterm(fPos);
                    FunctionSymbol f = fApp.getRootSymbol();
                    List<Type> fArgTypes = types.lookupArgumentTypes(f);
                    Type varType = fArgTypes.get(fIndex);
                    Collection<FunctionSymbol> constructorsForVarType = sortToConstructors.get(varType);
                    collectConstantInstances(result, rule, entry.getKey(), constructorsForVarType);
                    // do not add the original non-linear rule to result
                    changed = true;
                    break; // linearize only one variable of a rule per recursive call
                }
            }
        }
        if (changed) { // do another check for non-left-linear rules
            return linearize(result, types, sortToConstructors);
        }
        return result;
    }

    /**
     * Substitute variable in rule by each constant in constructorsForVarType
     * (which may also contain non-constants) and add the resulting rules to
     * result.
     *   
     * @param result
     * @param rule
     * @param variable
     * @param constructorsForVarType
     */
    private void collectConstantInstances(Set<Rule> result,
            Rule rule,
            TRSVariable variable,
            Collection<FunctionSymbol> constructorsForVarType) {
        boolean changed = false;
        for (FunctionSymbol c : constructorsForVarType) {
            if (c.getArity() == 0) { // instantiate by constants only
                TRSFunctionApplication cApp = TRSTerm.createFunctionApplication(c);
                TRSSubstitution subst = TRSSubstitution.create(variable, cApp);
                Rule newRule = rule.applySubstitution(subst);
                result.add(newRule);
                changed = true;
            }
        }
        if (Globals.useAssertions) {
            assert changed : "No constants found!";
        }
    }

    /**
     * Checks whether all value types are also theory types for the given qtrs,
     * theoryTypes, and types. Value types are the smallest set given by:
     * <ul>
     *  <li>All theory types are value types.</li>
     *  <li>If there is a rule f(t1,...,tn) -> ... whose result type is a
     *      value type, then also the types of t1, ..., tn must be value types.</li>
     * </ul>
     *
     * @param qtrs
     * @param theoryTypes
     * @param types
     * @return whether all value types are also theory types for the given
     *  parameters
     */
    private boolean areAllValueTypesTheoryTypes(QTRSProblem qtrs, Set<Type> theoryTypes, TrsTypes types) {
        // all defined functions that map to value sorts must have value sorts
        // as parameter types; since value sorts will later be mapped to theory
        // sorts on LCTRS level, we need to ensure that we do not need to
        // include value sorts that cannot easily be mapped to a supported
        // theory
        Set<FunctionSymbol> definedSymbols = qtrs.getDefinedSymbolsOfR();
        for (FunctionSymbol f : definedSymbols) {
            FunctionSymbolSimpleType fTypes = types.lookupType(f);
            Type returnType = fTypes.getReturnType();
            if (theoryTypes.contains(returnType)) {
                // are any of the argument types problematic?
                List<Type> argumentTypes = fTypes.getArgumentTypes();
                for (Type type : argumentTypes) {
                    if (! theoryTypes.contains(type)) {
                        return false;
                    }
                }
            }
        }
        return true;
    }

    /**
     * Checks that R does not overlap with P and that R is locally confluent
     * (incomplete check of joinability).
     *
     * @param qdp
     * @param aborter
     * @return whether
     */
    private boolean checkMNOC(QDPProblem qdp, Abortion aborter) {
        ImmutableSet<Rule> P = qdp.getP();
        QTRSProblem QR = qdp.getRwithQ();
        ImmutableSet<Rule> R = QR.getR();

        if (!MNOCProcessor.rDoesNotOverlapWithP(R, P, QR.getRuleMap())) {
            return false;
        }
        if (QR.getCriticalPairs().isLocallyConfluent(LOCAL_CONFLUENCE_TEST_DEPTH, aborter) != YNM.YES) {
            return false;
        }
        return true;
    }

    /**
     * Guesses which types may correspond to Nats or Bool. Bool must have
     * exactly two function symbols, both constants. Nats must have exactly
     * two function symbols, one a constant and the other unary and recursive
     * (i.e., its argument type is also Nats). An outcome where only one of
     * the two types is found is possible.
     *
     * @param sortToConstructors
     * @param types
     * @return a List of guesses which types may correspond to Nats and Bool
     *  (if any) 
     */
    private List<TheoryTypeGuess> guessTheoryTypes(CollectionMap<Type, FunctionSymbol> sortToConstructors, TrsTypes types) {
        // (2) What are candidates for Nats/Bool?
        // - Bool has two constants as constructors (wlog the lex. smaller name is 'false')
        // - Nats has two symbols as constructors: a constant and a recursive unary constructor
        // What are candidates for predefined functions?
        List<Type> boolCandidates = new ArrayList<>();
        List<Type> natCandidates = new ArrayList<>();
        typeCandidate : for (Map.Entry<Type, Collection<FunctionSymbol>> typeAndConstructors : sortToConstructors.entrySet()) {
            Collection<FunctionSymbol> constructorsForType = typeAndConstructors.getValue();
            if (constructorsForType.size() != 2) {
                continue; // both Bool and Nats have size 2
            }
            int constantsSeen = 0;
            int unarySeen = 0;
            for (FunctionSymbol f : constructorsForType) {
                switch (f.getArity()) {
                    case 0 -> { constantsSeen++; }
                    case 1 -> { unarySeen++; }
                    default -> { continue typeCandidate; }
                }
            }
            if (constantsSeen == 2) {
                boolCandidates.add(typeAndConstructors.getKey());
            } else if (unarySeen == 1) {
                if (Globals.useAssertions) {
                    assert constantsSeen == 1;
                }
                natCandidates.add(typeAndConstructors.getKey());
            }
            // else neither Bool nor Nats
        }
        // a result with just one of {Bool, Nats} can be useful; use
        // null to make sure that the case is considered
        if (boolCandidates.isEmpty()) {
            if (natCandidates.isEmpty()) {
                return List.of(); // no candidates found for either type
            }
            boolCandidates.add(null);
        }
        if (natCandidates.isEmpty()) {
            natCandidates.add(null);
        }
        List<TheoryTypeGuess> result = new ArrayList<>();
        for (Type boolCandidate : boolCandidates) {
            for (Type natCandidate : natCandidates) {
                Set<Type> otherTypes = new LinkedHashSet<>();
                for (Type type : sortToConstructors.keySet()) {
                    if (! type.equals(boolCandidate) && ! type.equals(natCandidate)) {
                        otherTypes.add(type);
                    }
                }
                TheoryTypeGuess guess = new TheoryTypeGuess(Optional.ofNullable(boolCandidate),
                    Optional.ofNullable(natCandidate), otherTypes);
                result.add(guess);
            }
        }
        return result;
    }

    /**
     * Returns the constructor symbols of R based on R's signature.
     *
     * @param qdp a QDPProblem of the shape (P, Q, R)
     * @return the constructor symbols of R based on R's signature
     */
    private Set<FunctionSymbol> getConstructors(QDPProblem qdp) {
        QTRSProblem qtrs = qdp.getRwithQ();
        Set<FunctionSymbol> constructors = new LinkedHashSet<>(qtrs.getRSignature());
        constructors.removeAll(qtrs.getDefinedSymbolsOfR());
        return constructors;
    }

    /**
     * Infers simple types for qdp. The implementation currently uses
     * infrastructure introduced for finding lower complexity bounds.
     *
     * @param qdp
     * @return a typing for qdp
     */
    private TrsTypes inferTypes(QDPProblem qdp) {
        Set<Rule> allRules = new LinkedHashSet<>(qdp.getR());
        allRules.addAll(qdp.getP());
        Set<FunctionSymbol> definedSymbolsPR = CollectionUtils.getRootSymbols(allRules);
        Set<FunctionSymbol> allSymbols = qdp.getPRSignature();
        Set<aprove.verification.complexity.LowerBounds.BasicStructures.Rule> rulesForTypeInference =
                new LinkedHashSet<>();
        for (Rule rule : qdp.getR()) {
            rulesForTypeInference.add(
                new aprove.verification.complexity.LowerBounds.BasicStructures.Rule(
                    rule.getLeft(), rule.getRight()));
        }
        for (Rule rule : qdp.getP()) {
            rulesForTypeInference.add(
                new aprove.verification.complexity.LowerBounds.BasicStructures.Rule(
                    rule.getLeft(), rule.getRight()));
        }
        return TypeInference.infer(rulesForTypeInference, allSymbols, definedSymbolsPR);
    }

    /**
     * Represents theory symbols on LCTRS level together with their theory mapping.
     * Also includes information of the return type (Bool vs Int).
     */
    public static enum TheorySymbol {
        FALSE(FALSE_TERM, true),
        TRUE(TRUE_TERM, true),
        ZERO(ZERO_TERM, false),
        SUCC(TRSTerm.createFunctionApplication(PFHelper.ADD, VAR0, ONE_TERM), false),
        LE(TRSTerm.createFunctionApplication(PFHelper.LE, VAR0, VAR1), true),
        LT(TRSTerm.createFunctionApplication(PFHelper.LT, VAR0, VAR1), true),
        GE(TRSTerm.createFunctionApplication(PFHelper.GE, VAR0, VAR1), true),
        GT(TRSTerm.createFunctionApplication(PFHelper.GT, VAR0, VAR1), true),
        // EQ is overloaded on theory level
        EQ_BOOL(TRSTerm.createFunctionApplication(PFHelper.EQ, VAR0, VAR1), true),
        EQ_NAT(TRSTerm.createFunctionApplication(PFHelper.EQ, VAR0, VAR1), false),
        AND(TRSTerm.createFunctionApplication(FunctionSymbol.create("and", 2), VAR0, VAR1), true),
        OR(TRSTerm.createFunctionApplication(FunctionSymbol.create("or", 2), VAR0, VAR1), true),
        NOT(TRSTerm.createFunctionApplication(FunctionSymbol.create("not", 1), VAR0), true),
        PLUS(TRSTerm.createFunctionApplication(PFHelper.ADD, VAR0, VAR1), false),
        TIMES(TRSTerm.createFunctionApplication(PFHelper.MUL, VAR0, VAR1), false);

        private final TRSFunctionApplication theoryTerm;
        private final boolean mapsToBool;

        private TheorySymbol(TRSFunctionApplication theoryTerm, boolean mapsToBool) {
            this.theoryTerm = theoryTerm;
            this.mapsToBool = mapsToBool;
        }

        public TRSFunctionApplication getTheoryTerm() {
            return this.theoryTerm;
        }

        public boolean returnsBool() {
            return this.mapsToBool;
        }
    }

    /**
     * Triple of type for boolean values, type for natural numbers,
     * and remaining types. We may not necessarily find such types,
     * so we use Optional<Type> instead of Type.
     */ 
    private static record TheoryTypeGuess(Optional<Type> bool, Optional<Type> nat, Set<Type> otherTypes) {

        /**
         * Returns the theory types actually present in this.
         *
         * @return the theory types actually present in this
         */
        public Set<Type> getTheoryTypes() {
            if (this.bool.isPresent()) {
                if (this.nat.isPresent()) {
                    return Set.of(this.bool.get(), this.nat.get());
                }
                return Set.of(this.bool.get());
            }
            if (this.nat.isPresent()) {
                return Set.of(this.nat.get());
            }
            return Set.of();
        }
        // private record deliberately left otherwise empty without parameter
        // checks; it is up to the surrounding class to use it sensibly
    }

    /**
     * A constrained term is a term with a list of logical constraints
     * (the list is an implicit conjunction).
     */
    private record ConstrainedTerm(TRSTerm term, List<TRSTerm> constraintConjuncts) {
        // deliberately empty, it's just a tuple
    }

    /**
     * Rewrite rule for LCTRSs over the theory of integers. Geared towards
     * export for external solving.
     */
    private static record IntLCTRSRule(TRSFunctionApplication left, TRSTerm right, List<TRSTerm> constraintConjuncts,
        List<TRSVariable> boolVars, List<TRSVariable> intVars) {
        // deliberately empty, it's just a tuple
    }

    /**
     * DP Problem for LCTRSs over the theory of integers. Implementation is
     * currently geared towards solving via export rather than via
     * AProVE-internal processors or algorithms.
     */
    private static record IntLCDPProblem(Set<IntLCTRSRule> p, Set<IntLCTRSRule> r,
        boolean minimal, TrsTypes typeInfo,
        Map<FunctionSymbol, FunctionSymbolSimpleType> witnessConstants) {

        /**
         * Returns the term signature of this IntLCDPProblem (in the LCTRS
         * sense of "term signature": no theory symbols).
         *
         * @return the term signature of this IntLCDPProblem; no theory symbols!
         */
        private Set<FunctionSymbol> getTermSignature() {
            Set<FunctionSymbol> result = new LinkedHashSet<>();
            for (Set<IntLCTRSRule> rules : List.of(this.p, this.r)) {
                for (IntLCTRSRule rule : rules) {
                    for (TRSTerm t : List.of(rule.left(), rule.right())) {
                        // the constraint component of the IntLCTRSRule must
                        // not contain symbols from the term signature
                        result.addAll(CollectionUtils.getFunctionSymbols(t));
                    }
                }
            }
            Iterator<FunctionSymbol> resultIter = result.iterator();
            while (resultIter.hasNext()) {
                FunctionSymbol f = resultIter.next();
                if (! this.typeInfo.knows(f)) {
                    // remove theory symbols; these would be unknown to typeInfo
                    resultIter.remove();
                }
            }
            return result;
        }

        /**
         * Returns an ARI export of this IntLCDPProblem that can be handed to
         * an external tool.
         *
         * @return an ARI export of this IntLCDPProblem
         */
        public String toARI() {
            StringBuilder sb = new StringBuilder();
            sb.append("(format LCDP :smtlib 2.6");
            if (this.minimal) {
                sb.append(" :minimal");
            }
            sb.append(")\n\n");
            sb.append("(theory Ints)\n\n");
            collectARITypeDeclarations(sb);
            sb.append('\n');
            collectARIFunctionDeclarations(sb);
            if (! this.p.isEmpty()) {
                sb.append('\n');
                for (IntLCTRSRule rule : this.p) {
                    collectARI(rule, true, sb);
                }
            }
            if (! this.r.isEmpty()) {
                sb.append('\n');
                for (IntLCTRSRule rule : this.r) {
                    collectARI(rule, false, sb);
                }
            }
            return sb.toString();
        }

        /**
         * Collects an ARI export of the type declarations in sb.
         *
         * @param sb
         */
        private void collectARITypeDeclarations(StringBuilder sb) {
            for (Type type : this.typeInfo) {
                if (type.equals(LCTRS_BOOL) || type.equals(LCTRS_INT)) {
                    continue;
                }
                sb.append("(sort ");
                sb.append(type);
                sb.append(")\n");
            }
        }

        /**
         * Collects an ARI export of the function declarations in sb.
         *
         * @param sb
         */
        private void collectARIFunctionDeclarations(StringBuilder sb) {
            for (Set<FunctionSymbol> signatures : List.of(this.getTermSignature(), this.witnessConstants.keySet())) {
                for (FunctionSymbol f : signatures) {
                    sb.append("(fun ");
                    sb.append(f.getName());
                    if (f.getArity() == 0) {
                        sb.append(' ');
                        sb.append(this.typeInfo.lookupType(f).getReturnType());
                        sb.append(")\n");
                        continue;
                    }
                    sb.append(" (-> ");
                    FunctionSymbolSimpleType fDecl = this.typeInfo.lookupType(f);
                    for (Type argType : fDecl.getArgumentTypes()) {
                        sb.append(argType);
                        sb.append(' ');
                    }
                    sb.append(fDecl.getReturnType());
                    sb.append("))\n");
                }
            }
        }

        /**
         * Converts rule together with isDP to ARI format and adds the result
         * to sb.
         *
         * @param rule
         * @param isDP
         * @param sb
         */
        private static void collectARI(IntLCTRSRule rule, boolean isDP, StringBuilder sb) {
            sb.append(isDP ? "(dprule " : "(rule ");
            collectARI(rule.left(), sb);
            sb.append(' ');
            collectARI(rule.right(), sb);
            collectARI(rule.constraintConjuncts(), sb);
            if (rule.boolVars().size() + rule.intVars().size() > 0) {
                sb.append(" :var (");
                collectARIVarDecls(rule.boolVars(), "Bool", sb);
                if (rule.boolVars().size() > 0 && rule.intVars().size() > 0) {
                    sb.append(' ');
                }
                collectARIVarDecls(rule.intVars(), "Int", sb);
                sb.append(')');
            }
            sb.append(")\n");
        }

        /**
         * Adds type declarations for variables to the ARI export of a rule
         * to sb.
         *
         * @param vars
         * @param typeName
         * @param sb
         */
        private static void collectARIVarDecls(List<TRSVariable> vars,
                String typeName, StringBuilder sb) {
            if (vars.isEmpty()) {
                return;
            }            
            boolean first = true;
            for (TRSVariable variable : vars) {
                if (first) {
                    first = false;
                } else {
                    sb.append(' ');
                }
                sb.append('(');
                sb.append(variable);
                sb.append(' ');
                sb.append(typeName);
                sb.append(')');
            }
        }

        /**
         * Converts t to ARI format and adds the result to sb.
         *
         * @param t
         * @param sb
         */
        private static void collectARI(TRSTerm t, StringBuilder sb) {
            if (t.isVariable()) {
                sb.append(t);
                return;
            }
            TRSFunctionApplication fApp = (TRSFunctionApplication) t;
            FunctionSymbol f = fApp.getRootSymbol();
            if (f.getArity() > 0) {
                sb.append('(');
            }
            sb.append(f.getName());
            for (TRSTerm arg : fApp.getArguments()) {
                sb.append(' ');
                collectARI(arg, sb);
            }
            if (f.getArity() > 0) {
                sb.append(')');
            }
        }

        /**
         * Converts conjuncts to ARI format and adds the result to sb.
         *
         * @param conjuncts to be converted to an ARI representation of an
         *  n-ary "and" of its elements after a :guard declaration that
         *  will be added to sb if conjuncts is non-empty; no-op otherwise
         *
         * @param sb
         */
        private static void collectARI(List<TRSTerm> conjuncts, StringBuilder sb) {
            if (conjuncts.isEmpty()) {
                return;
            }
            sb.append(" :guard ");
            if (conjuncts.size() == 1) {
                collectARI(conjuncts.getFirst(), sb);
                return;
            }
            sb.append("(and");
            for (TRSTerm conjunct : conjuncts) {
                sb.append(' ');
                collectARI(conjunct, sb);
            }
            sb.append(')');
        }
    }

    /**
     * A proof object for the QDPToLCDPProcessor with the relevant information
     * for export.
     */
    public class QDPToLCDPProof extends QDPProof {

        private final QDPProblem oldQDP;
        private final TrsTypes typeInfo;
        private final TheoryTypeGuess theoryTypeGuess;
        private final Map<FunctionSymbol, TheorySymbol> qdpSymsToTheorySyms;
        private final IntLCDPProblem lcDPProblem;
        private final List<String> externalToolCall;
        private final List<String> externalToolResponse;
        private final QTRSProblem newQTRS;

        public QDPToLCDPProof(QDPProblem oldQDP,
                TrsTypes typeInfo, TheoryTypeGuess theoryTypeGuess,
                Map<FunctionSymbol, TheorySymbol> qdpSymsToTheorySyms,
                IntLCDPProblem lcDPProblem, List<String> externalToolCall,
                List<String> externalToolResponse, QTRSProblem newQTRS) {
            this.oldQDP = oldQDP;
            this.typeInfo = typeInfo;
            this.theoryTypeGuess = theoryTypeGuess;
            this.qdpSymsToTheorySyms = qdpSymsToTheorySyms;
            this.lcDPProblem = lcDPProblem;
            this.externalToolCall = externalToolCall;
            this.externalToolResponse = externalToolResponse;
            this.newQTRS = newQTRS;
        }

        @Override
        public String export(Export_Util o, VerbosityLevel level) {
            StringBuilder sb = new StringBuilder();
            sb.append("Finiteness of the given QDP Problem was proved, conditional on termination of the TRS R.");
            sb.append(o.linebreak());
            sb.append(o.cond_linebreak());
            sb.append("After inference of simple types, the following theory mapping was used:");
            sb.append(o.linebreak());
            sb.append(o.cond_linebreak());
            for (Map.Entry<FunctionSymbol, TheorySymbol> oldToNew : this.qdpSymsToTheorySyms.entrySet()) {
                // rename Ffoo back to foo for proof presentation to the user
                FunctionSymbol ff = oldToNew.getKey();
                FunctionSymbol f = FunctionSymbol.create(ff.getName().replaceFirst(USER_DEFINED_FUNCTION_PREFIX, ""), ff.getArity());
                sb.append(f.export(o));
                sb.append(o.appSpace());
                sb.append(" = ");
                sb.append(o.appSpace());
                sb.append(oldToNew.getValue().getTheoryTerm());
                sb.append(o.linebreak());
            }
            sb.append(o.cond_linebreak());
            sb.append("The following LCTRS DP Problem was passed to the external tool with command \"");
            sb.append(this.externalToolCall.stream()
                .collect(Collectors.joining(" ")));
            sb.append("\":");
            sb.append(o.linebreak());
            sb.append(o.cond_linebreak());
            sb.append(o.preFormatted(this.lcDPProblem.toARI()));
            sb.append(o.cond_linebreak());
            sb.append("The following termination proof was provided by the external tool:");
            sb.append(o.linebreak());
            sb.append(o.cond_linebreak());
            for (String line : this.externalToolResponse) {
                sb.append(o.preFormatted(line));
                sb.append(o.linebreak());
            }
            return sb.toString();
        }
    }

    public static class Arguments {
        // timeout in seconds for external tool, 0 or negative means none
        public int externalTimeout = -1;
        // allow nested recursion in R?
        public boolean allowNestedRecursion = false;
    }
}
