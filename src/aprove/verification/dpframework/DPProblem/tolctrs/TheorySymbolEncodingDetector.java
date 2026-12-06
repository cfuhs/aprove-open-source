package aprove.verification.dpframework.DPProblem.tolctrs;

import immutables.ImmutableCreator;
import immutables.ImmutableSet;

import java.util.Collection;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Optional;
import java.util.Set;

import aprove.Globals;
import aprove.verification.complexity.LowerBounds.Types.FunctionSymbolSimpleType;
import aprove.verification.complexity.LowerBounds.Types.TrsTypes;
import aprove.verification.complexity.LowerBounds.Types.Type;
import aprove.verification.dpframework.BasicStructures.Rule;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.dpframework.BasicStructures.Utility.EquivalenceChecker;
import aprove.verification.dpframework.DPProblem.QDPProblem;
import aprove.verification.dpframework.DPProblem.Processors.QDPToLCDPProcessor;
import aprove.verification.dpframework.DPProblem.Processors.QDPToLCDPProcessor.TheorySymbol;
import aprove.verification.dpframework.TRSProblem.QTRSProblem;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.Utility.GenericStructures.CollectionMap;

/**
 * Detects instances of TRS encodings of functions on Bool and Nats
 * (in zero-succ notation). Currently uses isomorphism checks with
 * known encodings.  
 */
public class TheorySymbolEncodingDetector {

    // for our known encodings of theory functions
    private static final FunctionSymbol FALSE_SYM = FunctionSymbol.create("false", 0);
    private static final FunctionSymbol TRUE_SYM = FunctionSymbol.create("true", 0);
    private static final FunctionSymbol ZERO_SYM = FunctionSymbol.create("zero", 0);
    private static final FunctionSymbol SUCC_SYM = FunctionSymbol.create("succ", 1);

    private static final FunctionSymbol AND_SYM = FunctionSymbol.create("and", 2);
    private static final FunctionSymbol OR_SYM = FunctionSymbol.create("or", 2);
    private static final FunctionSymbol NOT_SYM = FunctionSymbol.create("not", 1);

    private static final FunctionSymbol EQ_BOOL_SYM = FunctionSymbol.create("eqBool", 2);
    private static final FunctionSymbol EQ_NAT_SYM = FunctionSymbol.create("eqNat", 2);

    private static final FunctionSymbol GE_SYM = FunctionSymbol.create("geq", 2);
    private static final FunctionSymbol GT_SYM = FunctionSymbol.create("gt", 2);
    private static final FunctionSymbol LE_SYM = FunctionSymbol.create("leq", 2);
    private static final FunctionSymbol LT_SYM = FunctionSymbol.create("lt", 2);

    private static final FunctionSymbol PLUS_SYM = FunctionSymbol.create("plus", 2);
    private static final FunctionSymbol TIMES_SYM = FunctionSymbol.create("times", 2);

    // shortcuts for constants
    private static final TRSTerm FALSE_TERM = TRSTerm.createFunctionApplication(FALSE_SYM);
    private static final TRSTerm TRUE_TERM = TRSTerm.createFunctionApplication(TRUE_SYM);
    private static final TRSTerm ZERO_TERM = TRSTerm.createFunctionApplication(ZERO_SYM);

    // variables for our mapping of function symbols to theory terms
    private static final TRSVariable VAR0 = TRSTerm.createVariable("x1");
    private static final TRSVariable VAR1 = TRSTerm.createVariable("x2");

    // template rules
    private static final List<QTRSProblem> AND_RULES = List.of(andRules1(), andRules2());
    private static final List<QTRSProblem> OR_RULES = List.of(orRules1(), orRules2());
    private static final List<QTRSProblem> NOT_RULES = List.of(notRules1());

    private static final List<QTRSProblem> GE_RULES = List.of(geRules1(), geRules2());
    private static final List<QTRSProblem> GT_RULES = List.of(gtRules1(), gtRules2());
    private static final List<QTRSProblem> LE_RULES = List.of(leRules1(), leRules2());
    private static final List<QTRSProblem> LT_RULES = List.of(ltRules1(), ltRules2());

    private static final List<QTRSProblem> EQ_BOOL_RULES = List.of(eqBoolRules1(), eqBoolRules2());
    private static final List<QTRSProblem> EQ_NAT_RULES = List.of(eqNatRules1(), eqNatRules2());

    private static final List<QTRSProblem> PLUS_RULES = List.of(plusRules1(), plusRules2(), plusRules3(), plusRules4());
    private static final List<QTRSProblem> TIMES_RULES = List.of(timesRules1(), timesRules2(), timesRules3(), timesRules4());

    /**
     * Detects/guesses which function symbols correspond to theory symbols
     * based on the information provided in the parameters
     *
     * @param qdp we want to know which symbols encode predefined theory
     *  functions 
     * @param typeInfo the typing to use
     * @param sortToConstructors the mapping of sorts to their constructors
     * @param bool we may have determined what type corresponds to Bool
     * @param nat we may have determined what type corresponds to Nat
     * @return a (partial) map of function symbols in qdp to corresponding
     *  theory types on LCTRS level 
     */
    public static Map<FunctionSymbol, TheorySymbol> guessTheorySymbols(QDPProblem qdp,
        TrsTypes typeInfo,
        CollectionMap<Type, FunctionSymbol> sortToConstructors,
        Optional<Type> bool, Optional<Type> nat) {

        Map<FunctionSymbol, TheorySymbol> result = new LinkedHashMap<>();
        FunctionSymbol ffalse = null;
        FunctionSymbol ftrue = null;
        FunctionSymbol fzero = null;
        FunctionSymbol fsucc = null;
        if (bool.isPresent()) {
            Type boolType = bool.get();
            Collection<FunctionSymbol> boolConstructors = sortToConstructors.get(boolType);
            if (boolConstructors.size() != 2) {
                throw new IllegalArgumentException("Expected Bool type of size 2, found size "
                        + boolConstructors.size() + "!");
            }
            boolean first = true;
            for (FunctionSymbol c : boolConstructors) {
                if (c.getArity() != 0) {
                    throw new IllegalArgumentException("Expected arity 0 for Bool constructors, found: "
                        + c.getArity());
                }
                if (first) {
                    ffalse = c; // provisional assignment
                    first = false;
                } else {
                    // heuristic: true > false. everything would work fine
                    // also with the inverse heuristic, but we need to make
                    // some choice.
                    if (c.compareTo(ffalse) > 0) {
                        ftrue = c;
                    } else {
                        ftrue = ffalse;
                        ffalse = c;
                    }
                }
            }
            result.put(ftrue, TheorySymbol.TRUE);
            result.put(ffalse, TheorySymbol.FALSE);
        }
        if (nat.isPresent()) {
            Type natType = nat.get();
            Collection<FunctionSymbol> natConstructors = sortToConstructors.get(natType);
            if (natConstructors.size() != 2) {
                throw new IllegalArgumentException("Expected Nat type of size 2, found size "
                        + natConstructors.size() + "!");
            }
            for (FunctionSymbol c : natConstructors) {
                switch (c.getArity()) {
                    case 0 -> fzero = c;
                    case 1 -> fsucc = c;
                    default -> throw new IllegalArgumentException("Expected Nat constructors to have arity 0 or 1, found: "
                            + c.getArity());
                }
            }
            if (fzero == null) {
                throw new IllegalArgumentException("Expected constant constructor in Nat sort!");
            }
            if (fsucc == null) {
                throw new IllegalArgumentException("Expected unary constructor in Nat sort!");
            }
            result.put(fzero, TheorySymbol.ZERO);
            result.put(fsucc, TheorySymbol.SUCC);
        }

        // now that we have the constructors, let's find some defined symbols.
        // issue: the rules for 'ge' and 'lt' are isomorphic (and so are those
        // for 'gt' and 'le', and so are those for 'and' and 'or')
        // => we must tell our equivalence checker what is 'false' and 'true'
        // and it would be "nice to have" to do so also for 'zero' and 'succ'

        Map<FunctionSymbol, ImmutableSet<Rule>> fToRules = qdp.getRwithQ().getRuleMap();
        Map<FunctionSymbol, QTRSProblem> boolBoolFunctions = new LinkedHashMap<>();
        Map<FunctionSymbol, QTRSProblem> natBoolFunctions = new LinkedHashMap<>();
        Map<FunctionSymbol, QTRSProblem> natNatFunctions = new LinkedHashMap<>();

        for (Map.Entry<FunctionSymbol, ImmutableSet<Rule>> fAndRules : fToRules.entrySet()) {
            FunctionSymbol definedSymbol = fAndRules.getKey();
            FunctionSymbolSimpleType fSig = typeInfo.lookupType(definedSymbol); 
            Type returnType = fSig.getReturnType();
            if (bool.isPresent() && bool.get().equals(returnType)) {
                // bool(^2) -> bool or nat^2 -> bool?
                List<Type> argTypes = fSig.getArgumentTypes();
                if (argTypes.size() == 1 && argTypes.get(0).equals(bool.get())) { // NOT?
                    boolBoolFunctions.put(definedSymbol, QTRSProblem.create(fAndRules.getValue()));
                } else if (argTypes.size() == 2) {
                    if (argTypes.get(0).equals(bool.get()) && argTypes.get(1).equals(bool.get())) { // bool op?
                        boolBoolFunctions.put(definedSymbol, QTRSProblem.create(fAndRules.getValue()));
                    } else if (nat.isPresent() && argTypes.get(0).equals(nat.get()) && argTypes.get(1).equals(nat.get())) {
                        natBoolFunctions.put(definedSymbol, QTRSProblem.create(fAndRules.getValue()));
                    }
                }
            } else if (nat.isPresent() && nat.get().equals(returnType)) {
                // nat^2 -> nat?
                List<Type> argTypes = fSig.getArgumentTypes();
                if (argTypes.size() == 2 && argTypes.get(0).equals(nat.get()) && argTypes.get(1).equals(nat.get())) {
                    natNatFunctions.put(definedSymbol, QTRSProblem.create(fAndRules.getValue()));
                }
            }
            // else not a candidate for equivalence to a theory symbol
        }

        Map<TheorySymbol, List<QTRSProblem>> encodings = prepareEncodings();
        Map<TheorySymbol, FunctionSymbol> theorySymbolToTemplateSymbol = theorySymbolToTemplateSymbol();

        // we know that the following symbol equivalences between a template
        // and the symbols of the given QDPProblem need to hold
        Map<FunctionSymbol, FunctionSymbol> templateToQdpConstructors = new LinkedHashMap<>();
        if (ffalse != null) {
            templateToQdpConstructors.put(FALSE_SYM, ffalse);
        }
        if (ftrue != null) {
            templateToQdpConstructors.put(TRUE_SYM, ftrue);
        }
        if (fzero != null) {
            templateToQdpConstructors.put(ZERO_SYM, fzero);
        }
        if (fsucc != null) {
            templateToQdpConstructors.put(SUCC_SYM, fsucc);
        }
        checkCandidates(result, boolBoolFunctions, natBoolFunctions, natNatFunctions,
                    templateToQdpConstructors, encodings, theorySymbolToTemplateSymbol);
        return result;
    }

    /**
     * Returns a map from defined theory symbols to known TRS encodings
     * of the functions.
     *
     * @return a map from defined theory symbols to known TRS encodings
     */
    private static Map<TheorySymbol, List<QTRSProblem>> prepareEncodings() {
        Map<TheorySymbol, List<QTRSProblem>> result = new LinkedHashMap<>();
        result.put(TheorySymbol.AND, AND_RULES);
        result.put(TheorySymbol.OR, OR_RULES);
        result.put(TheorySymbol.NOT, NOT_RULES);
        result.put(TheorySymbol.EQ_BOOL, EQ_BOOL_RULES);
        result.put(TheorySymbol.EQ_NAT, EQ_NAT_RULES);
        result.put(TheorySymbol.GE, GE_RULES);
        result.put(TheorySymbol.GT, GT_RULES);
        result.put(TheorySymbol.LE, LE_RULES);
        result.put(TheorySymbol.LT, LT_RULES);
        result.put(TheorySymbol.PLUS, PLUS_RULES);
        result.put(TheorySymbol.TIMES, TIMES_RULES);
        return result;
    }

    /**
     * Returns a map of theory symbols to symbols used in the TRS encoding
     * templates.
     *
     * @return a map of theory symbols to symbols used in the TRS encoding
     *  templates
     */
    private static Map<TheorySymbol, FunctionSymbol> theorySymbolToTemplateSymbol() {
        Map<TheorySymbol, FunctionSymbol> result = new LinkedHashMap<>();
        // constructors
        result.put(TheorySymbol.FALSE, FALSE_SYM);
        result.put(TheorySymbol.TRUE, TRUE_SYM);
        result.put(TheorySymbol.ZERO, ZERO_SYM);
        result.put(TheorySymbol.SUCC, SUCC_SYM);
        // defined symbols
        result.put(TheorySymbol.AND, AND_SYM);
        result.put(TheorySymbol.OR, OR_SYM);
        result.put(TheorySymbol.NOT, NOT_SYM);
        result.put(TheorySymbol.EQ_BOOL, EQ_BOOL_SYM);
        result.put(TheorySymbol.EQ_NAT, EQ_NAT_SYM);
        result.put(TheorySymbol.GE, GE_SYM);
        result.put(TheorySymbol.GT, GT_SYM);
        result.put(TheorySymbol.LE, LE_SYM);
        result.put(TheorySymbol.LT, LT_SYM);
        result.put(TheorySymbol.PLUS, PLUS_SYM);
        result.put(TheorySymbol.TIMES, TIMES_SYM);
        return result;
    }

    /**
     * Using a TRS equivalence (isomorphism) checker with template encodings,
     * checks whether result can be extended.
     *  
     * @param result confirmed mappings will be added here
     * @param boolBoolFunctions functions of type bool(^2) -> bool
     * @param natBoolFunctions functions of type nat^2 -> bool
     * @param natNatFunctions functions of type nat^2 -> nat
     * @param templateToQdpConstructors maps constructors from our template
     *  rules to constructors of the rules in R
     * @param encodings known encodings of theory symbols
     * @param theorySymbolToTemplateSymbol mapping from theory symbols to
     *  the symbols encoding them in the template TRSs 
     */
    private static void checkCandidates(Map<FunctionSymbol, TheorySymbol> result,
            Map<FunctionSymbol, QTRSProblem> boolBoolFunctions,
            Map<FunctionSymbol, QTRSProblem> natBoolFunctions,
            Map<FunctionSymbol, QTRSProblem> natNatFunctions,
            Map<FunctionSymbol, FunctionSymbol> templateToQdpConstructors,
            Map<TheorySymbol, List<QTRSProblem>> encodings,
            Map<TheorySymbol, FunctionSymbol> theorySymbolToTemplateSymbol) {

        // we ask the equivalence checker whether there is an extension of
        // templateToQdpConstructors such that replacing the function symbols
        // of the template rules would make them identical to the rules in the
        // user's rule sets
        for (Map.Entry<FunctionSymbol, QTRSProblem> fToQTRS : boolBoolFunctions.entrySet()) {
            FunctionSymbol f = fToQTRS.getKey();
            QTRSProblem userQTRS = fToQTRS.getValue();
            int arity = f.getArity();
            List<TheorySymbol> theorySymsToCheck = (arity == 1)
                        ? List.of(TheorySymbol.NOT)
                        : List.of(TheorySymbol.AND, TheorySymbol.OR, TheorySymbol.EQ_BOOL);
            findEquivalences(result, theorySymsToCheck, userQTRS, encodings, theorySymbolToTemplateSymbol, templateToQdpConstructors);
        }
        for (Map.Entry<FunctionSymbol, QTRSProblem> fToQTRS : natBoolFunctions.entrySet()) {
            QTRSProblem userQTRS = fToQTRS.getValue();
            List<TheorySymbol> theorySymsToCheck = List.of(TheorySymbol.GE, TheorySymbol.GT,
                TheorySymbol.LE, TheorySymbol.LT, TheorySymbol.EQ_NAT);
            findEquivalences(result, theorySymsToCheck, userQTRS, encodings, theorySymbolToTemplateSymbol, templateToQdpConstructors);
        }
        for (Map.Entry<FunctionSymbol, QTRSProblem> fToQTRS : natNatFunctions.entrySet()) {
            QTRSProblem userQTRS = fToQTRS.getValue();
            List<TheorySymbol> theorySymsToCheck = List.of(TheorySymbol.PLUS, TheorySymbol.TIMES);
            // note the order: searching for times needs knowledge of plus symbol to work
            findEquivalences(result, theorySymsToCheck, userQTRS, encodings, theorySymbolToTemplateSymbol, templateToQdpConstructors);
        }        
    }

    /**
     * Tries to refines the symbol equivalences detected so far in result.
     * 
     * @param result map of input function symbols to theory symbols; will be
     *  added to if further equivalences are found
     * @param theorySymsToCheck candidates for the given input
     * @param inputQTRS encodes a single function
     * @param encodings map from theory symbols to known encoding templates
     * @param theorySymbolToTemplateSymbol map from theory symbols to the
     *  symbols representing them in the encoding templates
     * @param templateToInputConstructors partial map of function symbols used
     *  in the templates to function symbols used in the input; will be
     *  refined by the found mapping if this call is successful
     */
    private static void findEquivalences(Map<FunctionSymbol, TheorySymbol> result,
            List<TheorySymbol> theorySymsToCheck,
            QTRSProblem inputQTRS,
            Map<TheorySymbol, List<QTRSProblem>> encodings,
            Map<TheorySymbol, FunctionSymbol> theorySymbolToTemplateSymbol,
            Map<FunctionSymbol, FunctionSymbol> templateToInputConstructors) {
        outer : for (TheorySymbol theorySym : theorySymsToCheck) {
            // hardcode call dependency of TIMES to PLUS in templates:
            // if the PLUS rules were not found, the TIMES rules do not compute
            // TIMES! TODO more general solution than hard-coding
            if (theorySym.equals(TheorySymbol.TIMES)
                    && ! result.containsValue(TheorySymbol.PLUS)) {
                continue;
            }

            List<QTRSProblem> theorySymEncodings = encodings.get(theorySym); 
            for (QTRSProblem templateQTRS : theorySymEncodings) {
                Map<FunctionSymbol, FunctionSymbol> symMap =
                        EquivalenceChecker.relate(templateQTRS, inputQTRS, templateToInputConstructors);
                if (symMap != null) {
                    FunctionSymbol templateSym = theorySymbolToTemplateSymbol.get(theorySym);
                    FunctionSymbol userSym = symMap.get(templateSym);
                    if (Globals.useAssertions) {
                        assert userSym != null;
                    }
                    result.put(userSym, theorySym);
                    templateToInputConstructors.putAll(symMap);
                    continue outer;
                }
            }
        }
    }

    /********** Rewrite rules known to define theory symbols on Bool and Nats follow **********/
    
    /**
     * plus(x, 0) -> x <br>
     * plus(x, s(y)) -> s(plus(x, y))
     *
     * @return the above rules
     */
    private static QTRSProblem plusRules1() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, ZERO_TERM),
            VAR0);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(SUCC_SYM, TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, VAR1)));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * plus(x, 0) -> x <br>
     * plus(x, s(y)) -> plus(s(x), y)
     *
     * @return the above rules
     */
    private static QTRSProblem plusRules2() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, ZERO_TERM),
            VAR0);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(PLUS_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * plus(0, y) -> y <br>
     * plus(s(x), y) -> s(plus(x, y))
     *
     * @return the above rules
     */
    private static QTRSProblem plusRules3() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, ZERO_TERM, VAR1),
            VAR1);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), VAR1),
            TRSTerm.createFunctionApplication(SUCC_SYM, TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, VAR1)));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * plus(0, y) -> y <br>
     * plus(s(x), y) -> plus(x, s(y))
     *
     * @return the above rules
     */
    private static QTRSProblem plusRules4() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, ZERO_TERM, VAR1),
            VAR1);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(PLUS_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), VAR1),
            TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * times(x, 0) -> 0 <br>
     * times(x, s(y)) -> plus(x, times(x, y))
     *
     * @return the above rules
     */
    private static QTRSProblem timesRules1() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, ZERO_TERM),
            ZERO_TERM);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(PLUS_SYM, VAR0, TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, VAR1)));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * times(x, 0) -> 0 <br>
     * times(x, s(y)) -> plus(times(x, y), x)
     *
     * @return the above rules
     */
    private static QTRSProblem timesRules2() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, ZERO_TERM),
            ZERO_TERM);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(PLUS_SYM, TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, VAR1), VAR0));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * times(0, y) -> 0 <br>
     * times(s(x), y) -> plus(y, times(x, y))
     *
     * @return the above rules
     */
    private static QTRSProblem timesRules3() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, ZERO_TERM, VAR1),
            ZERO_TERM);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), VAR1),
            TRSTerm.createFunctionApplication(PLUS_SYM, VAR1, TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, VAR1)));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * times(0, y) -> 0 <br>
     * times(s(x), y) -> plus(times(x, y), y)
     *
     * @return the above rules
     */
    private static QTRSProblem timesRules4() {
        Rule nonRec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, ZERO_TERM, VAR1),
            ZERO_TERM);
        Rule rec = Rule.create(
            TRSTerm.createFunctionApplication(TIMES_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), VAR1),
            TRSTerm.createFunctionApplication(PLUS_SYM, TRSTerm.createFunctionApplication(TIMES_SYM, VAR0, VAR1), VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonRec, rec)));
    }

    /**
     * ge(0, 0) -> true <br>
     * ge(0, s(y)) -> false <br>
     * ge(s(x), 0) -> true <br>
     * ge(s(x), s(y)) -> ge(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem geRules1() {
        Rule zeroZero = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM, ZERO_TERM, ZERO_TERM),
            TRUE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            FALSE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            TRUE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(GE_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(zeroZero, zeroSucc, succZero, succSucc)));
    }

    /**
     * ge(x, 0) -> true <br>
     * ge(0, s(y)) -> false <br>
     * ge(s(x), s(y)) -> ge(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem geRules2() {
        Rule varZero = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM, VAR0, ZERO_TERM),
            TRUE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            FALSE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(GE_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(varZero, zeroSucc, succSucc)));
    }

    /**
     * gt(0, 0) -> false <br>
     * gt(0, s(y)) -> false <br>
     * gt(s(x), 0) -> true <br>
     * gt(s(x), s(y)) -> gt(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem gtRules1() {
        Rule zeroZero = Rule.create(
            TRSTerm.createFunctionApplication(GT_SYM, ZERO_TERM, ZERO_TERM),
            FALSE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(GT_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            FALSE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(GT_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            TRUE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(GT_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(GT_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(zeroZero, zeroSucc, succZero, succSucc)));
    }

    /**
     * gt(0, y) -> false <br>
     * gt(s(x), 0) -> true <br>
     * gt(s(x), s(y)) -> gt(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem gtRules2() {
        Rule zeroVar = Rule.create(
            TRSTerm.createFunctionApplication(GT_SYM, ZERO_TERM, VAR1),
            FALSE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(GT_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            TRUE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(GT_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(GT_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(zeroVar, succZero, succSucc)));
    }

    /**
     * le(0, 0) -> true <br>
     * le(0, s(y)) -> true <br>
     * le(s(x), 0) -> false <br>
     * le(s(x), s(y)) -> le(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem leRules1() {
        Rule zeroZero = Rule.create(
            TRSTerm.createFunctionApplication(LE_SYM, ZERO_TERM, ZERO_TERM),
            TRUE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(LE_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRUE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(LE_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            FALSE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(LE_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(LE_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(zeroZero, zeroSucc, succZero, succSucc)));
    }

    /**
     * le(0, y) -> true <br>
     * le(s(x), 0) -> false <br>
     * le(s(x), s(y)) -> le(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem leRules2() {
        Rule varZero = Rule.create(
            TRSTerm.createFunctionApplication(LE_SYM, ZERO_TERM, VAR1),
            TRUE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(LE_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            FALSE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(LE_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(LE_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(varZero, succZero, succSucc)));
    }

    /**
     * lt(0, 0) -> false <br>
     * lt(0, s(y)) -> true <br>
     * lt(s(x), 0) -> false <br>
     * lt(s(x), s(y)) -> lt(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem ltRules1() {
        Rule zeroZero = Rule.create(
            TRSTerm.createFunctionApplication(LT_SYM, ZERO_TERM, ZERO_TERM),
            FALSE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(LT_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRUE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(LT_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            FALSE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(LT_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(LT_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(zeroZero, zeroSucc, succZero, succSucc)));
    }

    /**
     * lt(x, 0) -> false <br>
     * lt(0, s(y)) -> true <br>
     * lt(s(x), s(y)) -> lt(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem ltRules2() {
        Rule varZero = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM, VAR0, ZERO_TERM),
            FALSE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRUE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(GE_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(GE_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(varZero, zeroSucc, succSucc)));
    }

    /**
     * eq(0, 0) -> true <br>
     * eq(0, s(y)) -> false <br>
     * eq(s(x), 0) -> false <br>
     * eq(s(x), s(y)) -> eq(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem eqNatRules1() {
        Rule zeroZero = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, ZERO_TERM, ZERO_TERM),
            TRUE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            FALSE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            FALSE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(zeroZero, zeroSucc, succZero, succSucc)));
    }

    /**
     * eq(x, x) -> true <br>
     * eq(0, s(y)) -> false <br>
     * eq(s(x), 0) -> false <br>
     * eq(s(x), s(y)) -> eq(x, y)
     *
     * @return the above rules
     */
    private static QTRSProblem eqNatRules2() {
        Rule nonLin = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, VAR0, VAR0),
            TRUE_TERM);
        Rule zeroSucc = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, ZERO_TERM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            FALSE_TERM);
        Rule succZero = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), ZERO_TERM),
            FALSE_TERM);
        Rule succSucc = Rule.create(
            TRSTerm.createFunctionApplication(EQ_NAT_SYM,
                TRSTerm.createFunctionApplication(SUCC_SYM, VAR0), TRSTerm.createFunctionApplication(SUCC_SYM, VAR1)),
            TRSTerm.createFunctionApplication(EQ_NAT_SYM, VAR0, VAR1));
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonLin, zeroSucc, succZero, succSucc)));
    }

    /**
     * and(false, false) -> false <br>
     * and(false, true) -> false <br>
     * and(true, false) -> false <br>
     * and(true, true) -> true
     *
     * @return the above rules
     */
    private static QTRSProblem andRules1() {
        Rule falseFalse = Rule.create(
            TRSTerm.createFunctionApplication(AND_SYM, FALSE_TERM, FALSE_TERM),
            FALSE_TERM);
        Rule falseTrue = Rule.create(
            TRSTerm.createFunctionApplication(AND_SYM, FALSE_TERM, TRUE_TERM),
            FALSE_TERM);
        Rule trueFalse = Rule.create(
            TRSTerm.createFunctionApplication(AND_SYM, TRUE_TERM, FALSE_TERM),
            FALSE_TERM);
        Rule trueTrue = Rule.create(
            TRSTerm.createFunctionApplication(AND_SYM, TRUE_TERM, TRUE_TERM),
            TRUE_TERM);
        return QTRSProblem.create(ImmutableCreator.create(Set.of(falseFalse, falseTrue, trueFalse, trueTrue)));
    }

    /**
     * and(x, false) -> false <br>
     * and(false, y) -> false <br>
     * and(true, true) -> true
     *
     * @return the above rules
     */
    private static QTRSProblem andRules2() {
        Rule varFalse = Rule.create(
            TRSTerm.createFunctionApplication(AND_SYM, VAR0, FALSE_TERM),
            FALSE_TERM);
        Rule falseVar = Rule.create(
            TRSTerm.createFunctionApplication(AND_SYM, FALSE_TERM, VAR1),
            FALSE_TERM);
        Rule trueTrue = Rule.create(
            TRSTerm.createFunctionApplication(AND_SYM, TRUE_TERM, TRUE_TERM),
            TRUE_TERM);
        return QTRSProblem.create(ImmutableCreator.create(Set.of(varFalse, falseVar, trueTrue)));
    }

    /**
     * eq(false, false) -> true <br>
     * eq(false, true) -> false <br>
     * eq(true, false) -> false <br>
     * eq(true, true) -> true
     *
     * @return the above rules
     */
    private static QTRSProblem eqBoolRules1() {
        Rule falseFalse = Rule.create(
            TRSTerm.createFunctionApplication(EQ_BOOL_SYM, FALSE_TERM, FALSE_TERM),
            TRUE_TERM);
        Rule falseTrue = Rule.create(
            TRSTerm.createFunctionApplication(EQ_BOOL_SYM, FALSE_TERM, TRUE_TERM),
            FALSE_TERM);
        Rule trueFalse = Rule.create(
            TRSTerm.createFunctionApplication(EQ_BOOL_SYM, TRUE_TERM, FALSE_TERM),
            FALSE_TERM);
        Rule trueTrue = Rule.create(
            TRSTerm.createFunctionApplication(EQ_BOOL_SYM, TRUE_TERM, TRUE_TERM),
            TRUE_TERM);
        return QTRSProblem.create(ImmutableCreator.create(Set.of(falseFalse, falseTrue, trueFalse, trueTrue)));
    }

    /**
     * eq(x, x) -> true <br>
     * eq(true, false) -> false <br>
     * eq(false, true) -> false
     *
     * @return the above rules
     */
    private static QTRSProblem eqBoolRules2() {
        Rule nonLin = Rule.create(
            TRSTerm.createFunctionApplication(EQ_BOOL_SYM, VAR0, VAR0),
            TRUE_TERM);
        Rule falseTrue = Rule.create(
            TRSTerm.createFunctionApplication(EQ_BOOL_SYM, FALSE_TERM, TRUE_TERM),
            FALSE_TERM);
        Rule trueFalse = Rule.create(
            TRSTerm.createFunctionApplication(EQ_BOOL_SYM, TRUE_TERM, FALSE_TERM),
            FALSE_TERM);
        return QTRSProblem.create(ImmutableCreator.create(Set.of(nonLin, falseTrue, trueFalse)));
    }

    /**
     * or(false, false) -> false <br>
     * or(false, true) -> true <br>
     * or(true, false) -> true <br>
     * or(true, true) -> true
     *
     * @return the above rules
     */
    private static QTRSProblem orRules1() {
        Rule falseFalse = Rule.create(
            TRSTerm.createFunctionApplication(OR_SYM, FALSE_TERM, FALSE_TERM),
            FALSE_TERM);
        Rule falseTrue = Rule.create(
            TRSTerm.createFunctionApplication(OR_SYM, FALSE_TERM, TRUE_TERM),
            TRUE_TERM);
        Rule trueFalse = Rule.create(
            TRSTerm.createFunctionApplication(OR_SYM, TRUE_TERM, FALSE_TERM),
            TRUE_TERM);
        Rule trueTrue = Rule.create(
            TRSTerm.createFunctionApplication(OR_SYM, TRUE_TERM, TRUE_TERM),
            TRUE_TERM);
        return QTRSProblem.create(ImmutableCreator.create(Set.of(falseFalse, falseTrue, trueFalse, trueTrue)));
    }

    /**
     * or(false, false) -> false <br>
     * or(x, true) -> true <br>
     * or(true, y) -> true
     *
     * @return the above rules
     */
    private static QTRSProblem orRules2() {
        Rule falseFalse = Rule.create(
            TRSTerm.createFunctionApplication(OR_SYM, FALSE_TERM, FALSE_TERM),
            FALSE_TERM);
        Rule varTrue = Rule.create(
            TRSTerm.createFunctionApplication(OR_SYM, VAR0, TRUE_TERM),
            TRUE_TERM);
        Rule trueVar = Rule.create(
            TRSTerm.createFunctionApplication(OR_SYM, TRUE_TERM, VAR1),
            TRUE_TERM);
        return QTRSProblem.create(ImmutableCreator.create(Set.of(falseFalse, varTrue, trueVar)));
    }

    /**
     * not(false) -> true <br>
     * not(true) -> false
     * 
     * @return the above rules
     */
    private static QTRSProblem notRules1() {
        Rule falseRule = Rule.create(
            TRSTerm.createFunctionApplication(NOT_SYM, FALSE_TERM),
            TRUE_TERM);
        Rule trueRule = Rule.create(
            TRSTerm.createFunctionApplication(NOT_SYM, TRUE_TERM),
            FALSE_TERM);
        return QTRSProblem.create(ImmutableCreator.create(Set.of(falseRule, trueRule)));
    }
}
