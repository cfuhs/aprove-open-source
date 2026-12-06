package aprove.verification.dpframework.DPProblem.tolctrs;

import immutables.Immutable;

import java.util.ArrayList;
import java.util.Collection;
import java.util.LinkedHashSet;
import java.util.Set;

import aprove.verification.complexity.LowerBounds.Types.TrsTypes;
import aprove.verification.complexity.LowerBounds.Types.Type;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.Utility.FreshNameGenerator;
import aprove.verification.oldframework.Utility.GenericStructures.CollectionMap;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;

/**
 * Implements the algorithm for linear matching problems from Section 3 of
 *<p>
 * René Thiemann, Akihisa Yamada<br>
 * A verified algorithm for deciding pattern completeness with optimal
 * asymptotic complexity<br>
 * J. Log. Algebraic Methods Program. 151: 101129 (2026)<br>
 * https://doi.org/10.1016/j.jlamp.2026.101129
 *
 * @author Carsten Fuhs
 */
public class PatternProblem implements Immutable {

    public static final PatternProblem BOT = new PatternProblem(Set.of());
    public static final PatternProblem TOP = new PatternProblem(null);

    /** The set of matching problems that make up this. null means TOP. */
    private Set<MatchingProblem> matchingProblems;

    /**
     * @param matchingProblems elements will make up this PatternProblem
     */
    private PatternProblem(Set<MatchingProblem> matchingProblems) {
        this.matchingProblems = matchingProblems;
    }

    /**
     * Creates a new PatternProblem according to the parameters.
     *
     * @param matchingProblems elements will make up this PatternProblem;
     *  may be modified after object creation
     * @return a new PatternProblem according to the parameters
     */
    public static PatternProblem create(Set<MatchingProblem> matchingProblems) {
        return new PatternProblem(matchingProblems);
    }

    /**
     * Returns whether this PatternProblem is complete for the given parameters.
     *
     * @param typeInfo The type information used for instantiation steps.
     * @param typeToConstructors What are the constructors to consider for
     *  a given type?
     * @param fridge needs to be informed externally which variable names
     *  are already in use; the caller is responsible for making sure that
     *  there are no collisions with the variables in this PatternProblem
     * @return whether this PatternProblem is complete for the given parameters
     */
    public boolean isComplete(TrsTypes typeInfo,
        CollectionMap<Type, FunctionSymbol> typeToConstructors,
        FreshNameGenerator fridge) {
        // first try reduce(); apply (instantiate) only when there is
        // no other choice
        PatternProblem pp = this.normalize();
        if (pp.isTop()) { // this (sub)problem is indeed complete
            return true;
        }
        // there must be some mp with x ~ f(...) in mp; do a case analysis on x
        Pair<TRSVariable, Type> instantiateMe = null;
        for (MatchingProblem mp : pp.matchingProblems) {
            instantiateMe = mp.isInstantiatable(typeInfo);
            if (instantiateMe != null) {
                break; // found it!
            }
        }
        if (instantiateMe == null) {
            // Should this ever be able to happen?
            return false;
        }
        Collection<FunctionSymbol> constructorsForType = typeToConstructors.get(instantiateMe.y);

        // now specialize this with all options for instantiating our chosen
        // variable and prove completeness for all the options separately
        for (FunctionSymbol c : constructorsForType) {
            TRSFunctionApplication cWithFreshVars = makeMostGeneralInstance(c, fridge);
            TRSSubstitution subst = TRSSubstitution.create(instantiateMe.x, cWithFreshVars);
            PatternProblem instantiatedPP = pp.instantiate(subst);
            if (! instantiatedPP.isComplete(typeInfo, typeToConstructors, fridge)) {
                return false;
            }
        }
        // we have escaped from the recursive calls, so completeness holds!
        return true;
    }

    /**
     * Applies reduce() on this until a normal form is reached and returns this
     * normal form.
     *
     * @return a normal form of this PatternProblem wrt reduce()
     */
    public PatternProblem normalize() {
        PatternProblem ppOld = this;
        while (true) {
            PatternProblem ppNew = ppOld.reduce();
            if (ppNew == null) { // npNew is a normal form
                return ppOld;
            }
            ppOld = ppNew;
        }
    }

    /**
     * Tries to make a reduction step with (success), (simp-mp), or
     * (remove-mp). Does not try (instantiate).
     *
     * @return null if this is in normal form; the result of reducing this
     *  PatternProblem using an inference rule otherwise
     */
    public PatternProblem reduce() {
        if (this.isBot() || this.isTop()) {
            return null;
        }
        Set<MatchingProblem> newMatchingProblems = new LinkedHashSet<>();
        boolean reduced = false;
        for (MatchingProblem mp : this.matchingProblems) {
            if (reduced) {
                // we made the reduction on an earlier matching problem;
                // copy the rest
                newMatchingProblems.add(mp);
                continue;
            }
            // (success)
            if (mp.isTop()) {
                return TOP;
            }
            MatchingProblem mpNormalized = mp.normalize();
            if (mpNormalized.isBot()) {
                // (remove-mp)
                reduced = true;
                continue;
            }
            // we keep mpNormalized one way or another
            newMatchingProblems.add(mpNormalized);
            if (mpNormalized != mp) {
                // (simp-mp)
                reduced = true;
            }
        }
        if (reduced) {
            return new PatternProblem(newMatchingProblems);
        }
        return null;
    }

    /**
     * Instantiates this pattern problem using subst.
     *
     * @param subst
     * @return the PatternProblem resulting from instantiating this
     *  PatternProblem using subst
     */
    public PatternProblem instantiate(TRSSubstitution subst) {
        Set<MatchingProblem> newMatchingProblems = new LinkedHashSet<>();
        for (MatchingProblem mp : this.matchingProblems) {
            newMatchingProblems.add(mp.instantiate(subst));
        }
        return new PatternProblem(newMatchingProblems); 
    }

    /**
     * For a given function symbol f, create the term f(x1, ..., xn).
     *
     * @param f function symbol of arity n
     * @param fridge provides fresh variables
     * @return f(x1, ..., xn) for fresh variables x1, ..., xn
     */
    public static TRSFunctionApplication makeMostGeneralInstance(FunctionSymbol f, FreshNameGenerator fridge) {
        ArrayList<TRSTerm> args = new ArrayList<>();
        for (int i = 0; i < f.getArity(); i++) {
            String freshName = fridge.getFreshName(TRSTerm.STANDARD_PREFIX, false);
            args.add(TRSVariable.createVariable(freshName));
        }
        return TRSTerm.createFunctionApplication(f, args);
    }

    public boolean isBot() {
        return this.matchingProblems != null && this.matchingProblems.isEmpty();
    }

    public boolean isTop() {
        return this.matchingProblems == null;
    }

    @Override
    public String toString() {
        return this.matchingProblems.toString();
    }
}
