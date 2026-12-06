package aprove.verification.dpframework.DPProblem.Processors;

import java.util.Collections;
import java.util.Comparator;
import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.List;
import java.util.Map;
import java.util.Set;
import java.util.SortedSet;
import java.util.TreeSet;

import aprove.Globals;
import aprove.prooftree.Export.Utility.Export_Util;
import aprove.prooftree.Proofs.Proof;
import aprove.strategies.Abortions.Abortion;
import aprove.strategies.Abortions.AbortionException;
import aprove.strategies.Annotations.ParamsViaArgumentObject;
import aprove.verification.dpframework.Result;
import aprove.verification.dpframework.ResultFactory;
import aprove.verification.dpframework.BasicStructures.CollectionUtils;
import aprove.verification.dpframework.BasicStructures.Rule;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSSubstitution;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.DPProblem.QDPProblem;
import aprove.verification.dpframework.DPProblem.QDPProof;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.Logic.Implication;
import aprove.verification.oldframework.Logic.YNMImplication;
import aprove.verification.oldframework.Utility.VerbosityLevel;
import aprove.verification.oldframework.Utility.GenericStructures.Pair;

/**
 * Chains rules in P that must follow each other in a chain:
 * from s -> f#(t_1,...,t_n) and f#(s_1,...,s_n) -> v such that there is
 * a substitution &sigma; with &sigma;(s_i) = t_i generate s -> v&sigma;
 * and delete the two original rules in P. All combinations of such rules
 * must be considered, so the number of rules may increase.
 */
public class QDPChainingProcessor extends QDPProblemProcessor {

    private final boolean keepMinimality;
    private final boolean allowSelfChaining;
    private final boolean allowMakingSelfLoops;
    private final int maxLeft;
    private final int maxRight;

    @ParamsViaArgumentObject
    public QDPChainingProcessor(Arguments arguments) {
        this.keepMinimality = arguments.keepMinimality;
        this.allowSelfChaining = arguments.allowSelfChaining;
        this.allowMakingSelfLoops = arguments.allowMakingSelfLoops;
        this.maxLeft = arguments.maxLeft;
        this.maxRight = arguments.maxRight;
    }

    @Override
    public boolean isQDPApplicable(QDPProblem qdp) {
        // root symbols of lhss and rhss of P occur /only/ at the root of
        // lhss and rhss of P, and nowhere in R
        Set<FunctionSymbol> tupleSymbols = CollectionUtils.getTupleSymbols(qdp.getP(), qdp.getR());
        if (tupleSymbols == null) {
            return false;
        }
        // don't work on qdp if Q contains tuple symbols
        if (! Collections.disjoint(tupleSymbols, qdp.getQ().getSignature())) {
            return false;
        }
        // there is no point in trying to chain DPs if we do not have enough 
        return this.allowSelfChaining || qdp.getP().size() >= 2;
    }

    @Override
    protected Result processQDPProblem(QDPProblem qdp, Abortion aborter) throws AbortionException {
        Map<FunctionSymbol, Set<Rule>> rootToPRight = new LinkedHashMap<>();
        Map<FunctionSymbol, Set<Rule>> rootToPLeft = new LinkedHashMap<>();
        Set<FunctionSymbol> rRootsWithDefSymsBelow = new LinkedHashSet<>();

        // fill the above structures with information about qdp
        analyzeDPs(qdp, rootToPRight, rootToPLeft, rRootsWithDefSymsBelow);

        // if we want to keep minimality AND qdp actually is minimal,
        // don't try chainings that would unset the minimality flag
        boolean enforceMinimality = this.keepMinimality && qdp.getMinimal();
        Set<FunctionSymbol> definedSymbols = qdp.getRwithQ().getDefinedSymbolsOfR();
        SortedSet<Pair<FunctionSymbol, Integer>> rootsToTry = computeRootsToTry(rootToPRight,
            rootToPLeft, rRootsWithDefSymsBelow, definedSymbols, enforceMinimality);

        // visit candidate symbols one by one and try to chain their DPs
        nextCandidateSymbol : for (Pair<FunctionSymbol, Integer> rootSymAndScore : rootsToTry) {
            FunctionSymbol rootSym = rootSymAndScore.x;
            Set<Rule> pRight = rootToPRight.get(rootSym);
            Set<Rule> pLeft = rootToPLeft.get(rootSym);
            Map<Rule, Pair<Rule, Rule>> newToOldDPs = new LinkedHashMap<>();
            for (Rule dpRight : pRight) {
                for (Rule dpLeft : pLeft) {
                    if (! this.allowMakingSelfLoops) {
                        FunctionSymbol newLhsRoot = dpRight.getLeft().getRootSymbol();
                        FunctionSymbol newRhsRoot = ((TRSFunctionApplication) dpLeft.getRight()).getRootSymbol();
                        if (newLhsRoot.equals(newRhsRoot)) {
                            // don't go from g#(...) -> rootSym(...)
                            // and rootSym(...) -> g#(...)
                            // to g#(...) -> g#(...)
                            continue nextCandidateSymbol;
                        }
                    }
                    Rule dpChained = chainDPs(dpRight, dpLeft);
                    if (dpChained == null) {
                        // alas, this symbol is not chainable after all
                        continue nextCandidateSymbol;
                    }
                    newToOldDPs.put(dpChained, new Pair<>(dpRight, dpLeft));
                }
            }
            if (Globals.useAssertions) {
                assert ! newToOldDPs.isEmpty(); // nothing chained after all!
            }
            // still here? then we can build the new DP problem
            Set<Rule> newP = new LinkedHashSet<>();
            int removedCount = 0;
            for (Rule dp : qdp.getP()) {
                if (dp.getLeft().getRootSymbol().equals(rootSym) ||
                        ((TRSFunctionApplication) dp.getRight()).getRootSymbol().equals(rootSym)) {
                    // we don't keep old DPs with rootSym for the new QDPProblem
                    removedCount++;
                    continue;
                }
                newP.add(dp);
            }
            newP.addAll(newToOldDPs.keySet());
            int addedCount = newToOldDPs.size();

            // we may lose minimality depending on the choice of rootSym
            boolean newMinimal = qdp.getMinimal()
                    && ! rRootsWithDefSymsBelow.contains(rootSym);
            QDPProblem newQDP = QDPProblem.create(newP, qdp.getRwithQ(),
                newMinimal);
            Proof proof = new QDPChainingProof(qdp, newQDP, newToOldDPs,
                removedCount, addedCount);

            // SOUND is always given; EQUIVALENT in certain cases
            Implication implication = YNMImplication.SOUND;
            // (1) EQUIVALENT for full rewriting
            if (qdp.getQ().isEmpty()) {
                implication = YNMImplication.EQUIVALENT;
            }
            // (2) EQUIVALENT if there are no defined symbols in right-hand
            //     sides of pRight
            else if (! hasDefinedSymbolsInRhs(pRight, definedSymbols)) {
                implication = YNMImplication.EQUIVALENT;
            }
            // (3) EQUIVALENT if all right-hand sides in pLeft are linear
            else if (CollectionUtils.isRightLinear(pLeft)) {
                implication = YNMImplication.EQUIVALENT;
            }
            // (4) EQUIVALENT if R is confluent
            // use sufficient criterion for confluence:
            // R orthogonal = R left-linear and R non-overlapping
            else if (CollectionUtils.isLeftLinear(qdp.getR())
                    && ! CollectionUtils.isOverlapping(qdp.getR())) {
                implication = YNMImplication.EQUIVALENT;
            }
            return ResultFactory.proved(newQDP, implication, proof);
        }
        // still here? then no DP root symbol with suitable DPs was found
        return ResultFactory.unsuccessful("No chainable function symbol found.");
    }

    /**
     * Fills several auxiliary data structures with information about qdp for
     * this processor.
     *
     * @param qdp the problem to analyze.
     * @param rootToPRight to be filled with a map of all
     *  f# to { s -> r \in P | root(r) = f# } 
     * @param rootToPLeft to be filled with a map of all
     *  f# to { l -> t \in P | root(l) = f# }
     * @param rRootsWithDefSymsBelow to be filled with the function symbols f#
     *  such that there exists s -> f#(...g(...)...) in P where g is a defined
     *  symbol
     */
    private void analyzeDPs(QDPProblem qdp,
            Map<FunctionSymbol, Set<Rule>> rootToPRight,
            Map<FunctionSymbol, Set<Rule>> rootToPLeft,
            Set<FunctionSymbol> rRootsWithDefSymsBelow) {
        // root/tuple symbols of DPs and head symbols are the same for this
        // input, as confirmed by isQDPApplicable(qdp)
        Set<FunctionSymbol> rootSymbols = qdp.getHeadSymbols();
        for (FunctionSymbol f : rootSymbols) {
            rootToPRight.put(f, new LinkedHashSet<>());
            rootToPLeft.put(f, new LinkedHashSet<>());
        }
        Set<FunctionSymbol> defSyms = qdp.getRwithQ().getDefinedSymbolsOfR();

        for (Rule dp : qdp.getP()) {
            FunctionSymbol lRootSym = dp.getLeft().getRootSymbol();
            TRSFunctionApplication r = (TRSFunctionApplication) dp.getRight();
            FunctionSymbol rRootSym = r.getRootSymbol();

            Set<FunctionSymbol> rSyms = r.getFunctionSymbols();
            if (! Collections.disjoint(rSyms, defSyms)) {
                rRootsWithDefSymsBelow.add(rRootSym);
            }
            Set<Rule> pRight = rootToPRight.get(rRootSym);
            pRight.add(dp);
            Set<Rule> pLeft = rootToPLeft.get(lRootSym);
            pLeft.add(dp);
        }
    }

    /**
     * Returns the set of DP root symbols allowed for chaining by this
     * processor together with their score as |newDPs| - |oldDPs| (estimated)
     * as the "cost" of chaining them. The order is based first on the score
     * (small is better) and then on the function symbol. Takes minimality
     * requirements into account for set inclusion, but does not use them
     * for the order. Symbols are not included if they have defined symbols
     * below them in a left-hand side and -- depending on processor flags --
     * in a right-hand side. Symbols are not included either if their PLeft
     * or PRight would be larger than permitted by processor configuration.  
     *
     * @param rootToPRight maps f# to { s -> r \in P | root(r) = f# } 
     * @param rootToPLeft maps f# to { l -> t \in P | root(l) = f# }
     * @param rRootsWithDefSymsBelow { f# such that there exists
     *  s -> f#(...g(...)...) in P where g is a defined symbol }  
     * @param definedSymbols defined symbols to use for the computation
     * @param enforceMinimality do we need to enforce minimality for the
     *  current DP problem?
     * @return the set of DP root symbols allowed for chaining by this
     *  processor together with their score as |newDPs| - |oldDPs| (estimated)
     *  as the "cost" of chaining them
     */
    private SortedSet<Pair<FunctionSymbol, Integer>> computeRootsToTry(
            Map<FunctionSymbol, Set<Rule>> rootToPRight,
            Map<FunctionSymbol, Set<Rule>> rootToPLeft,
            Set<FunctionSymbol> rRootsWithDefSymsBelow,
            Set<FunctionSymbol> definedSymbols,
            boolean enforceMinimality) {
        Comparator<Pair<FunctionSymbol, Integer>> cmp =
                (rootWithScore1, rootWithScore2) -> {
                    int score1 = rootWithScore1.y;
                    int score2 = rootWithScore2.y;
                    // first order by score ...
                    if (score1 != score2) {
                        return score1 - score2;
                    }
                    // ... and in case of a tie, by FunctionSymbol 
                    return rootWithScore1.x.compareTo(rootWithScore2.x);
                };
        SortedSet<Pair<FunctionSymbol, Integer>> res = new TreeSet<>(cmp);
        outer : for (Map.Entry<FunctionSymbol, Set<Rule>> rootSymAndPRight : rootToPRight.entrySet()) {
            FunctionSymbol rootSym = rootSymAndPRight.getKey();
            if (enforceMinimality && rRootsWithDefSymsBelow.contains(rootSym)) {
                // chaining with rootSym would lose minimality, don't do it
                continue;
            }
            Set<Rule> pRight = rootSymAndPRight.getValue();
            Set<Rule> pLeft = rootToPLeft.get(rootSym);
            if (! this.allowSelfChaining && ! Collections.disjoint(pRight, pLeft)) {
                // we would self-chain with some DP, but we are not allowed
                continue;
            }
            int sizePRight = pRight.size();
            if (sizePRight > this.maxRight) {
                // too many DPs on the right for rootSym
                continue;
            }
            int sizePLeft = pLeft.size();
            if (sizePLeft > this.maxLeft) {
                // too many DPs on the left for rootSym
                continue;
            }

            // pLeft must not contain any DP with defined symbols
            for (Rule dp : pLeft) {
                Set<FunctionSymbol> dpLeftSyms = dp.getLeft().getFunctionSymbols();
                if (! Collections.disjoint(dpLeftSyms, definedSymbols)) {
                    continue outer;
                }
            }

            // we would end up with up to |pRight| * |pLeft| new DPs...
            int sizeNewDPs = sizePRight * sizePLeft;

            // ... and we would remove up to |pRight| + |pLeft| DPs
            // (the value is exact if we do not do self-chaining)
            int sizeOldDPs = sizePRight + sizePLeft;

            int score = sizeNewDPs - sizeOldDPs;
            res.add(new Pair<>(rootSym, score));
        }
        return res;
    }

    /**
     * Chains dpRight and dpLeft. Returns s -> t&mu; if r = l&mu; for some
     * substitution &mu;, {@code null} otherwise.
     *
     * @param dpRight s -> r
     * @param dpLeft l -> t
     * @return s -> t&mu; if r = l&mu; for some substitution &mu;,
     *  {@code null} otherwise 
     */
    private Rule chainDPs(Rule dpRight, Rule dpLeft) {
        TRSTerm r = dpRight.getRight();
        TRSFunctionApplication l = dpLeft.getLeft();
        TRSSubstitution mu = l.getMatcher(r);
        if (mu == null) {
            return null;
        }
        TRSTerm newRhs = dpLeft.getRight().applySubstitution(mu);
        Rule newDP = Rule.create(dpRight.getLeft(), newRhs);
        return newDP;
    }

    /**
     * Returns whether some s -> r in rules has some symbol in symbolsOfInterest.
     *
     * @param rules to be checked for the presence of certain symbols in their
     *  right-hand sides
     * @param symbolsOfInterest the symbols which might occur in the right-hand
     *  sides of rules
     * @return whether some s -> r in rules has some symbol in symbolsOfInterest
     */
    private boolean hasDefinedSymbolsInRhs(Set<Rule> rules, Set<FunctionSymbol> symbolsOfInterest) {
        for (Rule rule : rules) {
            TRSTerm rhs = rule.getRight();
            Set<FunctionSymbol> rhsSymbols = rhs.getFunctionSymbols();
            if (!Collections.disjoint(symbolsOfInterest, rhsSymbols)) {
                return true;
            }
        }
        return false;
    }

    private static class QDPChainingProof extends QDPProof {
        private final QDPProblem oldQDP;
        private final QDPProblem newQDP;
        private final Map<Rule, Pair<Rule, Rule>> newToOldDPs;
        private final int removedCount;
        private final int addedCount;

        /**
         * Initializes this QDPChainingProof with the constructor parameters.
         *
         * @param oldQDP the QDPProblem used as processor input
         * @param newQDP the QDPProblem returned by the processor
         * @param newToOldDPs the mapping of DPs added to newQDP to their
         *  original DPs in oldQDP
         * @param removedCount number of pairs that were removed
         * @param addedCount number of pairs that were generated
         */
        public QDPChainingProof(QDPProblem oldQDP, QDPProblem newQDP,
                Map<Rule, Pair<Rule, Rule>> newToOldDPs, int removedCount, int addedCount) {
            this.oldQDP = oldQDP;
            this.newQDP = newQDP;
            this.newToOldDPs = newToOldDPs;
            this.removedCount = removedCount;
            this.addedCount = addedCount;
        }

        @Override
        public String export(Export_Util o, VerbosityLevel level) {
            StringBuilder result = new StringBuilder();
            result.append("Chaining processor removed ")
                .append(this.removedCount)
                .append(" rules from P and added ")
                .append(this.addedCount)
                .append(" rules to P.")
                .append(o.newline())
                .append("The following chaining was used:");
            for (Map.Entry<Rule, Pair<Rule, Rule>> newToOldDPsEntry : this.newToOldDPs.entrySet()) {
                result.append(o.paragraph());
                result.append(o.export(newToOldDPsEntry.getKey()));
                result.append(o.linebreak());
                result.append(o.cond_linebreak());
                result.append("was obtained by chaining these two pairs:");
                result.append(o.linebreak());
                List<Rule> oldDPs = List.of(newToOldDPsEntry.getValue().x, newToOldDPsEntry.getValue().y);
                result.append(o.set(oldDPs, Export_Util.RULES));
            }
            return result.toString();
        }
    }

    public static class Arguments {
        // processor sets the minimality flag to false if v contains
        // defined symbols; should it be applicable in this case? 
        public boolean keepMinimality = true;

        // allow application of processor to f# with f#(...) -> f#(...) in P?
        public boolean allowSelfChaining = false;

        // allow chaining g#(...) -> f#(...) and f#(...) -> g#(...)
        // to g#(...) -> g#(...)?
        public boolean allowMakingSelfLoops = false;

        // maximum number of rules of the form f#(...) -> v in P to allow
        public int maxLeft = Integer.MAX_VALUE;

        // maximum number of rules of the form s -> f#(...) in P to allow
        public int maxRight = Integer.MAX_VALUE;
    }
}
