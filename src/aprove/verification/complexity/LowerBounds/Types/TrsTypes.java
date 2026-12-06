package aprove.verification.complexity.LowerBounds.Types;

import java.util.*;
import java.util.Map.Entry;

import aprove.prooftree.Export.Utility.*;
import aprove.verification.complexity.LowerBounds.Util.*;
import aprove.verification.dpframework.BasicStructures.*;
import aprove.verification.oldframework.BasicStructures.*;
import aprove.verification.oldframework.Utility.GenericStructures.*;


public class TrsTypes implements Iterable<Type>, Exportable {

    private Map<FunctionSymbol, FunctionSymbolSimpleType> types = new LinkedHashMap<>();

    public void declare(FunctionSymbol symbol, FunctionSymbolSimpleType type) {
        assert !this.types.containsKey(symbol) || this.types.get(symbol).equals(type);
        this.types.put(symbol, type);
    }

    public Type getReturnType(FunctionSymbol symbol) {
        return this.get(symbol).getReturnType();
    }

    public List<Type> getArgumentTypes(FunctionSymbol symbol) {
        return this.get(symbol).getArgumentTypes();
    }

    public Set<Type> getTypes() {
        Set<Type> res = new LinkedHashSet<>();
        for (FunctionSymbolSimpleType functionType : this.types.values()) {
            res.add(functionType.getReturnType());
            res.addAll(functionType.getArgumentTypes());
        }
        return res;
    }

    /**
     * Returns a set of all types that occur as an argument type for some
     * function. The set may be modified.
     *
     * @return a set of all types that occur as an argument type for some
     *  function
     */
    public Set<Type> getAllArgumentTypes() {
        Set<Type> res = new LinkedHashSet<>();
        for (FunctionSymbolSimpleType functionType : this.types.values()) {
            res.addAll(functionType.getArgumentTypes());
        }
        return res;
    }

    public FunctionSymbolSimpleType get(FunctionSymbol c) {
        if (c.getArity() == 0 && PFHelper.isInt(TRSTerm.createFunctionApplication(c))) {
            return FunctionSymbolSimpleType.Nats;
        } else if (c.equals(PFHelper.ADD) || c.equals(PFHelper.MUL)) {
            return new FunctionSymbolSimpleType(Type.Nats, Type.Nats, Type.Nats);
        } else if (c.equals(PFHelper.EQ) || c.equals(PFHelper.GE)) {
            return new FunctionSymbolSimpleType(Type.Bool, Type.Nats, Type.Nats);
        } else if (c.equals(PFHelper.TRUE.getSym())) {
            return FunctionSymbolSimpleType.Bool;
        } else if (c.equals(PFHelper.ITE)){
            return new FunctionSymbolSimpleType(Type.Nats, Type.Bool, Type.Nats, Type.Nats);
        } else {
            assert this.types.containsKey(c);
            return this.types.get(c);
        }
    }

    /**
     * Apply a type renaming of this TrsTypes object (not modified by this call)
     * and return the result.
     *
     * @param typeRenaming the typeRenaming to use; not modified by this call
     * @return a type-renamed version of this TrsTypes object
     */
    public TrsTypes rename(Map<Type, Type> typeRenaming) {
        TrsTypes result = new TrsTypes();
        for (Map.Entry<FunctionSymbol, FunctionSymbolSimpleType> fToDecl : types.entrySet()) {
            FunctionSymbol f = fToDecl.getKey();
            FunctionSymbolSimpleType fDecl = fToDecl.getValue();
            FunctionSymbolSimpleType newFDecl = fDecl.rename(typeRenaming);
            result.declare(f, newFDecl);
        }
        return result;
    }

    /**
     * Returns whether this TrsTypes object has a mapping for c.
     *
     * @param c some function symbol
     * @return whether this TrsTypes object has a mapping for c
     */
    public boolean knows(FunctionSymbol c) {
        return types.containsKey(c);
    }

    public FunctionSymbolSimpleType lookupType(FunctionSymbol c) {
        assert types.containsKey(c);
        return types.get(c);
    }

    public List<Type> lookupArgumentTypes(FunctionSymbol symbol) {
        return lookupType(symbol).getArgumentTypes();
    }

    public CollectionMap<Type, FunctionSymbol> group(Set<FunctionSymbol> symbols) {
        CollectionMap<Type, FunctionSymbol> res = new CollectionMap<>();
        for (FunctionSymbol s : symbols) {
            res.add(this.getReturnType(s), s);
        }
        return res;
    }

    /**
     * Returns the types of the variables below the root position of t,
     * or null in case of inconsistent information.
     *
     * @param t an arbitrary term
     * @return the types of the variables below the root position of t,
     *  or null in case of inconsistent information
     */
    public Map<TRSVariable, Type> getNonRootVariableTypes(TRSTerm t) {
        Map<TRSVariable, Type> result = new LinkedHashMap<>();
        boolean conflictFree = this.collectNonRootVariableTypes(t, result);
        return conflictFree ? result : null;
    }

    /**
     * Collects the types of variables that are not at the root of the
     * original term (if we have just a variable, the declarations of
     * function types in this TrsTypes object are not sufficient to
     * deduce the type of the variable).
     *
     * @param t an arbitrary term
     * @param typing type information collected so far
     * @return false if an inconsistent typing was found for some variable,
     *  true otherwise
     */
    private boolean collectNonRootVariableTypes(TRSTerm t, Map<TRSVariable, Type> typing) {
        if (t.isVariable()) { // not enough information; we must be at the root
            return true;
        }
        TRSFunctionApplication fApp = (TRSFunctionApplication) t;
        FunctionSymbol f = fApp.getRootSymbol();
        List<TRSTerm> args = fApp.getArguments();
        FunctionSymbolSimpleType fDecl = lookupType(f);
        List<Type> argTypes = fDecl.getArgumentTypes();
        for (int i = 0; i < f.getArity(); i++) {
            TRSTerm arg = args.get(i);
            if (arg.isVariable()) {
                Type varType = argTypes.get(i);
                Type oldType = typing.get(arg);
                if (oldType == null) { // seen the variable for the first time
                    typing.put((TRSVariable) arg, varType);
                } else if (! varType.equals(oldType)) { // variable type clash!
                    return false;
                }
                // else no action needed -- we haven't learned anything new
            } else {
                // visit arg, which must be a TRSFunctionApplication
                boolean result = this.collectNonRootVariableTypes(arg, typing);
                if (result == false) { // fail-fast
                    return false;
                }
            }
        }
        return true;
    }

    /**
     * Returns the typing of all variables of rule, or null if a variable
     * would have more than one type.
     *
     * @param rule
     * @return the typing of the variables in the left-hand side of rule,
     *  or null if the typing is inconsistent
     */
    public Map<TRSVariable, Type> getVariableTypes(Rule rule) {
        // all variables in the left-hand side, no variable at the root
        return this.getNonRootVariableTypes(rule.getLeft());
    }

    @Override
    public Iterator<Type> iterator() {
        return this.getTypes().iterator();
    }

    @Override
    public String export(Export_Util eu) {
        StringBuilder sb = new StringBuilder();
        for (Entry<FunctionSymbol, FunctionSymbolSimpleType> e : this.types.entrySet()) {
            FunctionSymbol f = e.getKey();
            FunctionSymbolSimpleType type = e.getValue();
            if (!type.equals(FunctionSymbolSimpleType.Nats)) {
                sb.append(f.export(eu));
                sb.append(eu.escape(" :: "));
                sb.append(type.export(eu));
                sb.append(eu.linebreak());
            }
        }
        return sb.toString();
    }

    @Override
    public String toString() {
        return this.export(new PLAIN_Util());
    }

    @Override
    public TrsTypes clone() {
        TrsTypes res = new TrsTypes();
        res.types.putAll(this.types);
        return res;
    }

    public void remove(FunctionSymbol f) {
        this.types.remove(f);
    }

}
