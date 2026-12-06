package aprove.verification.dpframework.DPProblem.Processors;

import java.util.Arrays;
import java.util.Collections;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import aprove.Globals;
import aprove.prooftree.Export.Utility.Export_Util;
import aprove.prooftree.Export.Utility.PLAIN_Util;
import aprove.prooftree.Proofs.Proof;
import aprove.strategies.Abortions.Abortion;
import aprove.strategies.Abortions.AbortionException;
import aprove.strategies.Annotations.NoParams;
import aprove.verification.dpframework.Result;
import aprove.verification.dpframework.ResultFactory;
import aprove.verification.dpframework.BasicStructures.Afs;
import aprove.verification.dpframework.BasicStructures.CollectionUtils;
import aprove.verification.dpframework.BasicStructures.Rule;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.dpframework.DPProblem.QDPProblem;
import aprove.verification.dpframework.DPProblem.QDPProof;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.Logic.YNMImplication;
import aprove.verification.oldframework.Utility.VerbosityLevel;

/**
 * A QDPFocusProcessor applies a focus function to P to drop some of its
 * arguments as they cannot influence termination. A focus function is an
 * argument filter that drops arguments of tuple symbols that occur only
 * linearly and only directly below the root on left-hand sides of rules
 * in P.
 */
@NoParams
public class QDPFocusProcessor extends QDPProblemProcessor {

    @Override
    public boolean isQDPApplicable(QDPProblem qdp) {
        // root symbols of lhss and rhss of P occur /only/ at the root of
        // lhss and rhss of P, and nowhere in R
        Set<FunctionSymbol> tupleSymbols = CollectionUtils.getTupleSymbols(qdp.getP(), qdp.getR());
        if (tupleSymbols == null) {
            return false;
        }
        // don't work on qdp if Q contains tuple symbols
        return Collections.disjoint(tupleSymbols, qdp.getQ().getSignature());
    }

    @Override
    protected Result processQDPProblem(QDPProblem qdp, Abortion aborter) throws AbortionException {
        Set<FunctionSymbol> tupleSymbols = qdp.getHeadSymbols();
        Map<FunctionSymbol, boolean[]> protoAfs = new LinkedHashMap<>();
        // 1. initially all tuple symbols ignore all arguments
        for (FunctionSymbol tupleSymbol : tupleSymbols) {
            int arity = tupleSymbol.getArity();
            boolean[] filter = new boolean[arity]; // initially all false: drop all arguments
            protoAfs.put(tupleSymbol, filter);
        }
        // 2. for all s = f#(s_1, ..., s_n) -> t \in P and all 1 <= i <= n,
        //    we must keep the ith argument of f#, s_i, if s_i is not a
        //    linear variable of s
        for (Rule dp : qdp.getP()) {
            TRSFunctionApplication s = dp.getLeft();
            boolean[] filter = protoAfs.get(s.getRootSymbol());
            for (int i = 0; i < s.getArity(); i++) {
                if (! isLinearVariableArgumentIn(s, i)) {
                    // we must keep the ith argument of f#, regardless of
                    // other DPs
                    filter[i] = true;
                }
            }
        }
        // 3. propagation:
        //    whenever s = f#(s_1, ..., s_n) -> g#(t_1, ..., t_m) \in P,
        //    argument position j is kept for g#, and
        //    x \in Var(t_j) \setminus Var(s after _current_ filtering),
        //    we must keep the argument position of x in s for f#
        //    (all rhs variables of a DP must also occur in the lhs)
        Set<FunctionSymbol> previouslyChangedSymbols = new LinkedHashSet<>(tupleSymbols);
        Set<FunctionSymbol> currentlyChangedSymbols;
        do {
            currentlyChangedSymbols = new LinkedHashSet<>();
            for (Rule dp : qdp.getP()) {
                // keep a set of symbols previouslyChangedSymbols whose
                // argument filters were changed in the previous iteration;
                // only DPs with rhss from this set need to be looked at in
                // the current iteration; updateFilter would return a symbol
                // to put into that set as currentlyChangedSymbols
                FunctionSymbol rhsRootSym = ((TRSFunctionApplication)dp.getRight()).getRootSymbol(); 
                if (previouslyChangedSymbols.contains(rhsRootSym)) {
                    // an argument of g# was marked as to be kept in the
                    // previous iteration, so make sure that its variables
                    // are kept in s as well
                    boolean filterWasUpdated = updateFilter(dp, protoAfs);
                    if (filterWasUpdated) {
                        // remember to check DPs with f# at the rhs root
                        // in the next iteration of the do-while loop
                        currentlyChangedSymbols.add(dp.getRootSymbol());
                        // we returned after propagating just /one/ variable
                        // below the i-th argument of the rhs, but there may
                        // be more to propagate from below g# at its
                        // arguments j > i => add rhsRootSym as well!
                        currentlyChangedSymbols.add(rhsRootSym);
                    }
                }
            }
            previouslyChangedSymbols = currentlyChangedSymbols;
        } while (! previouslyChangedSymbols.isEmpty());

        // extract the focus function ...
        Afs focusFunction = protoAfsToAfs(protoAfs);
        if (! focusFunction.isFiltering()) {
            return ResultFactory.unsuccessful("No arguments of tuple symbols could be filtered away!");
        }

        // ... and apply it to P
        QDPProblem newQdp = applyFocusFunction(focusFunction, qdp);
        Proof proof = new QDPFocusProof(qdp, newQdp, focusFunction);
        return ResultFactory.proved(newQdp, YNMImplication.EQUIVALENT, proof);
    }

    /**
     * Applies the given focusFunction to qdp, returns the result.
     *
     * @param focusFunction the focus function to apply to qdp
     * @param qdp the QDPProblem to which we want to apply the focus function
     *  to reduce arity of symbols in P
     * @return the QDPProblem after applying the focus function
     */
    private static QDPProblem applyFocusFunction(Afs focusFunction, QDPProblem qdp) {
        // possible optimization: filter at the root only, exploiting
        // the knowledge that here non-root terms are kept "as is"
        Set<Rule> newP = focusFunction.filterRules(qdp.getP());
        QDPProblem newQdp = QDPProblem.create(newP, qdp.getRwithQ(), qdp.getMinimal());
        return newQdp;
    }

    /**
     * Converts the protoAfs with filters for tuple symbols to a full Afs.
     *
     * @param protoAfs the mapping of tuple symbols to argument positions
     *  to keep/not keep
     * @return an Afs based on the information in protoAfs
     */
    private static Afs protoAfsToAfs(Map<FunctionSymbol, boolean[]> protoAfs) {
        Afs afs = new Afs();
        for (Map.Entry<FunctionSymbol, boolean[]> entry : protoAfs.entrySet()) {
            afs.setFiltering(entry.getKey(), entry.getValue());
        }
        return afs;
    }

    /**
     * Performs a propagation step for computing the focus function.
     *
     * @param dp a DP of the form f#(...) -> g#(...)
     * @param protoAfs maps function symbols at the root of the lhs and the rhs
     *  of dp to which arguments must be kept; will be updated if needed to
     *  preserve the variable condition for dp after filtering
     * @return whether the filter for f# was updated
     */
    private static boolean updateFilter(Rule dp, Map<FunctionSymbol, boolean[]> protoAfs) {
        TRSFunctionApplication lhs = dp.getLeft();
        FunctionSymbol lhsRoot = lhs.getRootSymbol();
        boolean[] lhsFilter = protoAfs.get(lhsRoot);
        Set<TRSVariable> lhsVarsAfterFiltering = computeVarsAfterFiltering(lhs, lhsFilter);

        TRSFunctionApplication rhs = (TRSFunctionApplication) dp.getRight();
        FunctionSymbol rhsRoot = rhs.getRootSymbol();
        boolean[] rhsFilter = protoAfs.get(rhsRoot);

        for (int j = 0; j < rhsRoot.getArity(); j++) {
            if (rhsFilter[j]) {
                // we keep the jth argument of rhsRoot, so make sure that
                // all its variables also occur in lhs after filtering
                // (no rhs-only variables!)
                Set<TRSVariable> rhsOnlyVars = rhs.getArgument(j).getVariables();
                rhsOnlyVars.removeAll(lhsVarsAfterFiltering);
                for (TRSVariable x : rhsOnlyVars) {
                    // x must occur below /some/ currently ignored argument in lhs
                    for (int i = 0; i < lhsRoot.getArity(); i++) {
                        if (! lhsFilter[i]) {
                            TRSTerm lhsArg = lhs.getArgument(i);
                            Set<TRSVariable> lhsArgVars = lhsArg.getVariables();
                            if (lhsArgVars.contains(x)) { // found it!
                                // we must keep the ith argument of lhsRoot
                                lhsFilter[i] = true;
                                // the set rhsOnlyVars has become stale, so return
                                return true;
                            }
                        }
                        // if we have not found x before the end of the last
                        // iteration of the innermost loop, something is amiss
                        if (Globals.useAssertions) {
                            assert i < lhsRoot.getArity() - 1 :
                                "Did not find " + x + " in " + lhs +
                                " when regarding only the following arguments: " +
                                Arrays.toString(lhsFilter);
                        }
                    }
                }
            }
        }
        return false;
    }

    /**
     * Returns the set of variables in t restricted to the arguments
     * of the root of t.
     *
     * @param t the term whose variables after filtering we want
     * @param tFilter indicates which arguments need to be regarded
     * @return the set of variables in t after applying tFilter to the
     *  root symbol
     */
    private static Set<TRSVariable> computeVarsAfterFiltering(TRSFunctionApplication t,
                                                              boolean[] tFilter) {
        Set<TRSVariable> result = new LinkedHashSet<>();
        for (int i = 0; i < t.getArity(); i++) {
            if (tFilter[i]) {
                t.getArgument(i).collectVariables(result);
            }
        }
        return result;
    }

    /**
     * Returns whether the ith argument of s is a linear variable of s.
     *
     * @param s a term of the form f#(s1, ..., si, ..., sn)
     * @param i the argument position of si in s
     * @return whether si is a linear variable of s
     */
    private static boolean isLinearVariableArgumentIn(TRSFunctionApplication s, int i) {
        TRSTerm si = s.getArgument(i);
        if (! si.isVariable()) {
            // si is not a /variable/, so it is not a linear variable of s 
            return false;
        }
        for (int j = 0; j < s.getArity(); j++) {
            if (j == i) {
                // don't check si itself for clashes with si
                continue;
            }
            TRSTerm sj = s.getArgument(j);
            if (sj.hasSubterm(si)) {
                // siVar is not a /linear/ variable in s
                return false;
            }
        }
        // none of s1, ..., s{i-1}, s{i+1}, ..., sn contains si,
        // so si truly is a linear variable in s
        return true;
    }

    private static class QDPFocusProof extends QDPProof {

        private final QDPProblem oldQdp;
        private final QDPProblem newQdp;
        private final Afs focusFunction;

        private QDPFocusProof(QDPProblem oldQdp, QDPProblem newQdp, Afs focusFunction) {
            this.oldQdp = oldQdp;
            this.newQdp = newQdp;
            this.focusFunction = focusFunction;
        }

        @Override
        public String export(Export_Util o, VerbosityLevel level) {
            return "Reduced arity of root symbols in P using the following focus function: " +
                    o.newline() +
                    o.export(this.focusFunction);
        }
    }
}
