package aprove.verification.dpframework.DPProblem.tolctrs;

import immutables.Immutable;

import java.util.Collection;
import java.util.List;

import aprove.verification.complexity.LowerBounds.Types.TrsTypes;
import aprove.verification.complexity.LowerBounds.Types.Type;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;

/**
 * A MatchingAtom has the form: left ~ right where left and right are
 * TRSTerms.
 *
 * @author Carsten Fuhs
 */
public record MatchingAtom(TRSTerm left, TRSTerm right) implements Immutable {

    /**
     * @return whether this is of the form f(...) ~ g(...) for f != g
     */
    public boolean clashes() {
        if (this.left.isVariable() || this.right.isVariable()) {
            return false;
        }
        FunctionSymbol leftRoot = ((TRSFunctionApplication) this.left).getRootSymbol();
        FunctionSymbol rightRoot = ((TRSFunctionApplication) this.right).getRootSymbol();
        return ! leftRoot.equals(rightRoot);
    }

    /**
     * If this is f(t_1, ..., t_n) ~ f(l_1, ..., l_n),
     * add {t_1 ~ l_1, ..., t_n ~ l_n} to coll.
     *
     * @return whether a decomposition took place
     */
    public boolean decomposeInto(Collection<MatchingAtom> coll) {
        if (this.left.isVariable() || this.right.isVariable()) {
            return false;
        }
        TRSFunctionApplication leftApp = (TRSFunctionApplication) this.left;
        TRSFunctionApplication rightApp = (TRSFunctionApplication) this.right;
        FunctionSymbol leftRoot = leftApp.getRootSymbol();
        FunctionSymbol rightRoot = rightApp.getRootSymbol();
        if (! leftRoot.equals(rightRoot)) {
            return false;
        }
        List<TRSTerm> leftArgs = leftApp.getArguments();
        List<TRSTerm> rightArgs = rightApp.getArguments();
        int length = leftArgs.size();
        for (int i = 0; i < length; i++) {
            coll.add(new MatchingAtom(leftArgs.get(i), rightArgs.get(i)));
        }
        return true;
    }

    /**
     * Returns a variable for instantiation together its type according to
     * typeInfo if this MatchingAtom is instantiatable; null otherwise.
     * A MatchingAtom is considered instantiatable iff has the form x ~ f(...)
     * for a variable x. In this case, x is returned together with the result
     * type of f, which is assumed to be the same as the type of x.
     *
     * @param typeInfo the type information to use for this check
     * @return a variable for instantiation together its type according to
     *  typeInfo if this MatchingAtom is instantiatable; null otherwise
     */
    public Pair<TRSVariable, Type> isInstantiatable(TrsTypes typeInfo) {
        if (this.left.isVariable() && ! this.right.isVariable()) {
            TRSVariable resultVar = (TRSVariable) this.left;
            TRSFunctionApplication rhsFApp = (TRSFunctionApplication) this.right;
            FunctionSymbol f = rhsFApp.getRootSymbol();
            Type resultType = typeInfo.lookupType(f).getReturnType();
            return new Pair<>(resultVar, resultType);
        }
        return null;
    }

    /**
     * Applies subst to lhs and rhs of this MatchingAtom and returns the result.
     *
     * @param subst a substitution
     * @return the MatchingAtom resulting from applying subst to this MatchingAtom
     * @throws NullPointerException if subst is null
     */
    public MatchingAtom instantiate(TRSSubstitution subst) {
        TRSTerm newLeft = this.left.applySubstitution(subst);
        TRSTerm newRight = this.right.applySubstitution(subst);
        return new MatchingAtom(newLeft, newRight);
    }

    @Override
    public String toString() {
        return this.left + "~" + this.right;
    }
}
