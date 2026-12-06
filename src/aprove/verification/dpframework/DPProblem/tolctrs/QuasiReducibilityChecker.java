package aprove.verification.dpframework.DPProblem.tolctrs;

import immutables.ImmutableMap;
import immutables.ImmutableSet;

import java.util.LinkedHashSet;
import java.util.Map;
import java.util.Set;

import aprove.verification.complexity.LowerBounds.Types.TrsTypes;
import aprove.verification.complexity.LowerBounds.Types.Type;
import aprove.verification.dpframework.BasicStructures.Rule;
import aprove.verification.dpframework.BasicStructures.TRSFunctionApplication;
import aprove.verification.dpframework.BasicStructures.TRSVariable;
import aprove.verification.dpframework.TRSProblem.QTRSProblem;
import aprove.verification.oldframework.BasicStructures.FunctionSymbol;
import aprove.verification.oldframework.Utility.FreshNameGenerator;
import aprove.verification.oldframework.Utility.GenericStructures.CollectionMap;

/**
 * Checker for Quasi-Reducibility based on the pattern-completeness check
 * for left-linear TRSs in the paper
 *<p>
 * René Thiemann, Akihisa Yamada<br>
 * A verified algorithm for deciding pattern completeness with optimal
 * asymptotic complexity<br>
 * J. Log. Algebraic Methods Program. 151: 101129 (2026)<br>
 * https://doi.org/10.1016/j.jlamp.2026.101129
 */
public class QuasiReducibilityChecker {

    /**
     * Checks for all defined symbols in qtrs whether their rules are
     * pattern-complete for the typing given in typeInfo and for the
     * constructor symbols given by typeToConstructors. Pattern-completeness
     * implies quasi-reducibility.
     * 
     * Current prerequisite: qtrs must be left-linear (no left-hand side may
     * contain some variable more than once).
     *
     * @param qtrs
     * @param typeInfo
     * @param typeToConstructors
     * @return whether qtrs is quasi-reducible
     * @throws IllegalArgumentException if some rule is not left-linear
     */
    public static boolean isQuasiReducible(QTRSProblem qtrs, TrsTypes typeInfo,
            CollectionMap<Type, FunctionSymbol> typeToConstructors) {
        ImmutableMap<FunctionSymbol, ImmutableSet<Rule>> ruleMap = qtrs.getRuleMap();
        // check for all defined symbols f: are the rules quasi-reducible?
        for (Map.Entry<FunctionSymbol, ImmutableSet<Rule>> fToRules : ruleMap.entrySet()) {
            FunctionSymbol f = fToRules.getKey();
            Set<Rule> fRules = fToRules.getValue();
            if (! isQuasiReducible(f, fRules, typeInfo, typeToConstructors)) {
                return false;
            }
        }
        return true;
    }

    /**
     * 
     * @param f defined symbol
     * @param rules contains all rules defining f
     * @param typeInfo
     * @param typeToConstructors
     * @return whether f is pattern-complete with the given rules and typing
     * @throws IllegalArgumentException if some rule is not left-linear
     */
    public static boolean isQuasiReducible(FunctionSymbol f,
            Set<Rule> rules, TrsTypes typeInfo,
            CollectionMap<Type, FunctionSymbol> typeToConstructors) {
        Rule nonLeftLinearRule = findNonLeftLinearRule(rules);
        if (nonLeftLinearRule != null) {
            throw new IllegalArgumentException("Found forbidden non-left-linear rule: "
                + nonLeftLinearRule);
        }
        if (rules.isEmpty()) {
            return true;
        }
        FreshNameGenerator fridge = prepareFNG(rules);
        TRSFunctionApplication fApp = PatternProblem.makeMostGeneralInstance(f, fridge);
        Set<MatchingProblem> matchingProblems = new LinkedHashSet<>();
        for (Rule rule : rules) {
            MatchingAtom ma = new MatchingAtom(fApp, rule.getLeft());
            matchingProblems.add(MatchingProblem.createSingleton(ma));
        }
        PatternProblem pp = PatternProblem.create(matchingProblems);
        return pp.isComplete(typeInfo, typeToConstructors, fridge);
    }

    /**
     * Returns a non-left-linear rule in rules if such a rule exists;
     * null otherwise.
     *
     * @param rules to be checked for non-left-linear rules
     * @return a non-left-linear rule in rules if such a rule exists;
     *  null otherwise
     */
    private static Rule findNonLeftLinearRule(Set<Rule> rules) {
        for (Rule rule : rules) {
            if (! rule.getLeft().isLinear()) {
                return rule;
            }
        }
        return null;
    }

    /**
     * Returns a FreshNameGenerator that will not return any name used for a
     * variable in the given rules.
     *
     * @param rules
     * @return a FreshNameGenerator that will not return any name used for a
     *  variable in the given rules
     */
    private static FreshNameGenerator prepareFNG(Set<Rule> rules) {
        Set<TRSVariable> vars = new LinkedHashSet<>();
        for (Rule rule : rules) {
            rule.getLeft().collectVariables(vars);
        }
        Set<String> usedNames = new LinkedHashSet<>();
        for (TRSVariable v : vars) {
            usedNames.add(v.getName());
        }
        return new FreshNameGenerator(usedNames, FreshNameGenerator.APPEND_NUMBERS);
    }
}
