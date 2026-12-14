package aprove.verification.dpframework.DPProblem.tolctrs;

import immutables.ImmutableSet;

import java.util.LinkedHashMap;
import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import aprove.verification.dpframework.BasicStructures.Rule;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSTerm;
import aprove.verification.dpframework.TRSProblem.QTRSProblem;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.Utility.Graph.Cycle;
import aprove.verification.oldframework.Utility.Graph.Node;
import aprove.verification.oldframework.Utility.Graph.SimpleGraph;

/**
 * Checks whether a QTRS has nested recursion, i.e., whether there is a rule
 * f(...) -> r such that r = ... g(... h(...) ...) ... for defined symbols
 * g and h that may call (or be) f, possibly transitively.
 */
public class NestedRecursionChecker {

    /**
     * Returns whether qtrs has nested recursion, i.e., whether there is a rule
     * f(...) -> r such that r = ... g(... h(...) ...) ... for defined symbols
     * g and h that may call (or be) f, possibly transitively.
     *
     * @param qtrs the problem we want to check for nested recursion
     * @return whether qtrs has a rule with nested recursion
     * @throws NullPointerException if qtrs is null
     */
    public static boolean hasNestedRecursion(QTRSProblem qtrs) {
        Set<FunctionSymbol> definedSymbols = qtrs.getDefinedSymbolsOfR();
        Map<FunctionSymbol, Node<FunctionSymbol>> fsToNodes = new LinkedHashMap<>(); 
        // an edge f -> g in the graph means that there is a rule of the shape
        // f(...) -> C[g(...)] for f, g defined symbols in R
        SimpleGraph<FunctionSymbol, Object> graph = new SimpleGraph<>();
        for (FunctionSymbol f : definedSymbols) {
            Node<FunctionSymbol> node = new Node<>(f);
            graph.addNode(node);
            fsToNodes.put(f, node);
        }
        Map<FunctionSymbol, ImmutableSet<Rule>> fsToRules = qtrs.getRuleMap();
        // add an edge f -> g whenever there is a rule f(...) -> C[g(...)]
        // for a defined symbol g
        for (Map.Entry<FunctionSymbol, ImmutableSet<Rule>> entry : fsToRules.entrySet()) {
            FunctionSymbol f = entry.getKey();
            Node<FunctionSymbol> fNode = fsToNodes.get(f);
            for (Rule rule : entry.getValue()) {
                TRSTerm rhs = rule.getRight();
                Set<FunctionSymbol> rhsSymbols = rhs.getFunctionSymbols();
                for (FunctionSymbol g : rhsSymbols) {
                    if (definedSymbols.contains(g)) {
                        Node<FunctionSymbol> gNode = fsToNodes.get(g);
                        graph.addEdge(fNode, gNode); // f calls g
                    }
                }
            }
        }
        // get the non-trivial SCCs of the graph:
        // they contain the mutually recursive functions
        Set<Cycle<FunctionSymbol>> sccs = graph.getSCCs();
        Set<Set<FunctionSymbol>> mutuallyRecursiveFunctions = new LinkedHashSet<>();
        for (Cycle<FunctionSymbol> scc : sccs) {
            Set<FunctionSymbol> mutuallyRecursive = scc.getNodeObjects();
            mutuallyRecursiveFunctions.add(mutuallyRecursive);
        }
        // now we have the information to check for nested recursion
        return hasNestedMutualRecursion(fsToRules, mutuallyRecursiveFunctions);
    }

    /**
     * Checks whether there is some f(...) -> ... g(... h(...) ...) ...
     * with f, g, h all mutually recursive with each other.
     *
     * @param fsToRules maps function symbols to the rules they define
     * @param mutuallyRecursiveFunctions the groups of function symbols
     *  known to be mutually recursive with each other
     * @return whether the rules of fsToRules have nested mutual recursion
     */
    private static boolean hasNestedMutualRecursion(Map<FunctionSymbol, ImmutableSet<Rule>> fsToRules,
            Set<Set<FunctionSymbol>> mutuallyRecursiveFunctions) {
        for (Set<FunctionSymbol> funs : mutuallyRecursiveFunctions) {
            for (FunctionSymbol f : funs) {
                Set<Rule> fRules = fsToRules.get(f);
                for (Rule fRule : fRules) {
                    TRSTerm rhs = fRule.getRight();
                    if (hasNestedOccurrencesOf(rhs, funs)) {
                        return true;
                    }
                }
            }
        }
        return false;
    }

    /**
     * Returns whether t has nested occurrences of syms, i.e., whether there
     * are positions p and pq with q != epsilon in t such that t|_p = f(...)
     * and t|_pq = g(...) for f, g \in syms.
     *
     * @param t the (sub)term that we are analyzing
     * @param syms the symbols whose presence we care about
     * @return whether t has nested occurrence of symbols in syms
     * @throws NullPointerException if t or syms is the null reference
     */
    private static boolean hasNestedOccurrencesOf(TRSTerm t, Set<FunctionSymbol> syms) {
        return hasNestedOccurrencesOf(t, syms, false);
    }

    /**
     * Returns whether t has nested occurrences of syms, i.e., whether there
     * are positions p and pq with q != epsilon in t such that t|_p = f(...)
     * and t|_pq = g(...) for f, g \in syms. The flag seenOneAbove indicates
     * whether we are currently looking for g (if the flag is true) or for f
     * (if the flag is false).
     *
     * @param t the (sub)term that we are analyzing
     * @param syms the symbols whose presence we care about
     * @param seenOneAbove have we seen an occurrence of a symbol from syms
     *  on the path to the current subterm t?
     * @return whether t has nested occurrence of symbols in syms
     * @throws NullPointerException if t or syms is the null reference
     */
    private static boolean hasNestedOccurrencesOf(TRSTerm t, Set<FunctionSymbol> syms, boolean seenOneAbove) {
        if (t.isVariable()) {
            // no function symbols in t
            return false;
        }
        TRSFunctionApplication fApp = (TRSFunctionApplication) t;
        FunctionSymbol rootSym = fApp.getRootSymbol();
        if (syms.contains(rootSym)) {
            if (seenOneAbove) {
                // rootSym is an inner occurrence below another
                return true;
            } else {
                // rootSym is an outermost occurrence; now go search for
                // an inner occurrence
                seenOneAbove = true;
            }
        }
        // check arguments with the current seenOneAbove
        for (TRSTerm arg : fApp.getArguments()) {
            if (hasNestedOccurrencesOf(arg, syms, seenOneAbove)) {
                return true;
            }
        }
        return false;
    }
}
