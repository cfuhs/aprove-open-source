package aprove.verification.dpframework.DPProblem.tolctrs;

import immutables.Immutable;

import java.util.LinkedHashSet;
import java.util.Objects;
import java.util.Set;

import aprove.verification.complexity.LowerBounds.Types.TrsTypes;
import aprove.verification.complexity.LowerBounds.Types.Type;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;

/**
 * A MatchingProblem is a set of MatchingAtoms or the 'never complete'
 * matching problem bot.
 *
 * @author Carsten Fuhs
 */
public class MatchingProblem implements Immutable {

    /** The 'never complete' matching problem, also known as \bot. */
    public static final MatchingProblem BOT = new MatchingProblem(null);

    /** Shortcut to the 'always complete' matching problem. */
    public static final MatchingProblem TOP = create(Set.of());

    /** The set of matching atoms. null means BOT. */
    private Set<MatchingAtom> matchingAtoms;

    /**
     * @param matchingAtoms the matching atoms to store in this
     *  MatchingProblem
     */
    private MatchingProblem(Set<MatchingAtom> matchingAtoms) {
        this.matchingAtoms = matchingAtoms;
    }

    /**
     * @param matchingAtoms the matching atoms to store in this
     *  MatchingProblem; may be modified after object creation
     */
    public static MatchingProblem create(Set<MatchingAtom> matchingAtoms) {
        return new MatchingProblem(new LinkedHashSet<>(matchingAtoms));
    }

    /**
     * @param matchingAtom the single matching atom to store in this
     *  MatchingProblem
     * @return a MatchingProblem with the given MatchingAtom
     */
    public static MatchingProblem createSingleton(MatchingAtom matchingAtom) {
        return new MatchingProblem(Set.of(matchingAtom));
    }

    /**
     * Returns a normal form of this MatchingProblem wrt reduction.
     *
     * @return a normal form of this MatchingProblem wrt reduction
     */
    public MatchingProblem normalize() {
        MatchingProblem mpOld = this;
        while (true) {
            MatchingProblem mpNew = mpOld.reduce();
            if (mpNew == null) { // npNew is a normal form
                return mpOld;
            }
            mpOld = mpNew;
        }
    }

    /**
     * Returns null if no reduction was possible, a matching problem resulting
     * from a single reduction step otherwise.
     *
     * @return null if no reduction was possible, a matching problem resulting
     *  from a single reduction step otherwise
     */
    public MatchingProblem reduce() {
        if (this.isBot() || this.isTop()) {
            return null; // bot or top cannot be reduced
        }
        Set<MatchingAtom> newMatchingAtoms = new LinkedHashSet<>();
        boolean reduced = false;
        outer : for (MatchingAtom ma : this.matchingAtoms) {
            if (reduced) {
                // we made the reduction on an earlier atom, copy the rest
                newMatchingAtoms.add(ma);
                continue;
            }
            // (clash)
            if (ma.clashes()) {
                return BOT; // no need to continue iterating
            }
            // (decompose)
            boolean decomposed = ma.decomposeInto(newMatchingAtoms);
            if (decomposed) {
                reduced = true;
                continue;
            }
            // (match)
            TRSTerm rhs = ma.right();
            if (! rhs.isVariable()) {
                continue; // no rules apply here
            }
            for (MatchingAtom otherMa : this.matchingAtoms) {
                if (otherMa != ma && otherMa.right().hasSubterm(rhs)) {
                    // (match) is not applicable here, we have found the
                    // variable rhs in some l for some other s~l
                    continue outer;
                }
            }
            // rhs not found in any l in s~l in this.matchingAtoms \setminus ma
            // => (match) is applicable, and we can drop ma
            reduced = true;
        }
        if (reduced) {
            return create(newMatchingAtoms);
        }
        return null; // no reduction anywhere
    }

    /**
     * Returns a pair of a variable in this MatchingProblem that can be
     * instantiated along with its type.
     *
     * @param typeInfo the typing to use
     * @return if some MatchingAtom in this MatchingProblem is
     *  instantiatable, a pair of the corresponding variable and its
     *  type is returned
     */
    public Pair<TRSVariable, Type> isInstantiatable(TrsTypes typeInfo) {
        for (MatchingAtom ma : this.matchingAtoms) {
            Pair<TRSVariable, Type> response = ma.isInstantiatable(typeInfo);
            if (response != null) {
                return response;
            }
        }
        return null;
    }

    /**
     * Instantiates this MatchingProblem by applying subst to all its terms.
     *
     * @param subst the substitution to use
     * @return an instantiated version of this MatchingProblem
     */
    public MatchingProblem instantiate(TRSSubstitution subst) {
        Set<MatchingAtom> newMatchingAtoms = new LinkedHashSet<>();
        for (MatchingAtom ma : this.matchingAtoms) {
            newMatchingAtoms.add(ma.instantiate(subst));
        }
        return new MatchingProblem(newMatchingAtoms);
    }

    /**
     * Returns whether this MatchingProblem is bot.
     *
     * @return whether this MatchingProblem is bot
     */
    public boolean isBot() {
        return this.matchingAtoms == null;
    }

    /**
     * Returns whether this MatchingProblem is top.
     *
     * @return whether this MatchingProblem is top
     */
    public boolean isTop() {
        return this.matchingAtoms != null && this.matchingAtoms.isEmpty();
    }

    @Override
    public String toString() {
        if (this.matchingAtoms == null) {
            return "BOT";
        }
        return this.matchingAtoms.toString();
    }

    @Override
    public int hashCode() {
        if (this.matchingAtoms == null) {
            return -1;
        }
        return this.matchingAtoms.hashCode();
    }

    @Override
    public boolean equals(Object obj) {
        if (this == obj) {
            return true;
        }
        if (!(obj instanceof MatchingProblem other)) {
            return false;
        }
        return Objects.equals(this.matchingAtoms, other.matchingAtoms);
    }
}
