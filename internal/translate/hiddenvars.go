package translate

import "go/types"

// The variables of another package that no state has (issue #1897).
//
// A trusted function can read a package-level variable of another package of the
// program, itself or in a function that it calls. If the variable can change, the
// model must not give one value for two calls. It does not if the variable is a
// field of the state of this package (packageViews): the contract of the function
// does not say that the field is the same after a call. But go2lean refuses many
// variables that change: a function, a pointer, a bytes.Buffer. Such a variable is
// in no state, and nothing says so to the importer. Then the trusted function is
// an input (unseenInputs). In the package of the variable go2lean gives an error
// at the variable, so its own functions need no
// rule.

// A globalVar is a package-level variable of the program.
type globalVar struct{ path, name string }

// findHiddenReads makes each function an input that names a variable of another package
// that can change and that is not in the state of this package.
func (t *translator) findHiddenReads() {
	for _, u := range t.stateUses {
		for v := range u.globals {
			u.input = u.input || v.path != t.pkg.Path() && !t.fixedVar(v) && !t.seenVar(u, v)
		}
	}
}

// findOwnHidden does the same for the variables of the package of t, for its importers:
// m is its model, which has the constants and the fields of the state.
func (t *translator) findOwnHidden(m *depModel) {
	for _, u := range m.stateUses {
		for v := range u.globals {
			u.input = u.input || v.path == t.pkg.Path() && !t.fixedVar(v) && m.fields[v.name] == ""
		}
	}
}

// fixedVar tells if v has one value for the whole run: the model of its package has
// it as a constant, or no code can write it.
func (t *translator) fixedVar(v globalVar) bool {
	m := t.opts.depModels[v.path]
	return m != nil && (m.consts[v.name] || m.unwritten[v.name])
}

// seenVar tells if v is a field of the state of one of the packages that a function
// with the use u can use the state of: that state is then in the one of this package.
func (t *translator) seenVar(u *stateUse, v globalVar) bool {
	m := t.opts.depModels[v.path]
	if m == nil || m.fields[v.name] == "" {
		return false
	}
	for path := range u.deps {
		if d := t.opts.depModels[path]; d != nil && d.err == nil && d.slots[packageSlot{v.path, m.fields[v.name]}] != "" {
			return true
		}
	}
	return false
}

// fieldNames gives the field of Mem of each variable of the package that is one.
func (t *translator) fieldNames() map[string]string {
	out := map[string]string{}
	for _, o := range t.stateFields() {
		out[o.Name()] = t.stateVars[o]
	}
	return out
}

// unwrittenVars gives the variables of the package that no code can write, also if
// the model does not have them.
func (t *translator) unwrittenVars() map[string]bool {
	out := map[string]bool{}
	for _, name := range t.pkg.Scope().Names() {
		if v, ok := t.pkg.Scope().Lookup(name).(*types.Var); ok && t.varWrite(v) == "" {
			out[name] = true
		}
	}
	return out
}
