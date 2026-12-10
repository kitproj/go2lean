package diff

import (
	"fmt"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/kitproj/go2lean/internal/translate"
)

// A Refutation is the result of go2lean refute: one input of a function,
// run in the Lean model and in Go, and the theorem that the contract of the
// function is false for that input.
type Refutation struct {
	Func string // the Lean name of the function
	Call string // the call, with the inputs as Go prints them

	// Requires tells if the input meets the requires lines of the contract.
	// If it does not, the input is not a counterexample, and the model is
	// not run.
	Requires bool
	// Lean is the result of the model, or "panic: <message>".
	Lean      string
	LeanPanic bool
	// Holds tells if the contract holds for the input: the model returns a
	// value for which the ensures lines are true (or it panics, and the
	// contract has //lean:may_panic).
	Holds bool
	// Go is the result of the Go function, or "panic: <message>".
	Go      string
	GoPanic bool

	// Theorem is the Lean file with the theorem ¬ F.spec, if the input is a
	// counterexample. Proved tells if Lean checked it, with Tactic; else
	// ProofError is the output of Lean.
	Theorem    string
	Proved     bool
	Tactic     string
	ProofError string
}

// Refute runs the function name of the package in dir on the inputs args
// (Go literals, one for each parameter, with the receiver first), in Go and
// in the Lean model, and proves that its contract is false for them.
// leanDir is the Lake project of the module, where the generated module of
// the package is built.
func Refute(dir, name string, args []string, leanDir string) (*Refutation, error) {
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		return nil, err
	}
	testPkg = res.Package
	var fn *translate.Func
	var names []string
	for i := range res.Funcs {
		names = append(names, res.Funcs[i].Name)
		if res.Funcs[i].Name == name {
			fn = &res.Funcs[i]
		}
	}
	if fn == nil {
		return nil, fmt.Errorf("package %s has no function %s that go2lean translates (a method is T.M); it has: %s",
			res.Package.Name(), name, strings.Join(names, ", "))
	}
	if fn.Trusted {
		return nil, fmt.Errorf("%s is trusted (//lean:trusted): it has no model to run", name)
	}
	sig := fn.Obj.Type().(*types.Signature)
	if sig.TypeParams().Len() > 0 || sig.RecvTypeParams().Len() > 0 {
		return nil, fmt.Errorf("%s is generic: go2lean refute takes a function with no type parameters", name)
	}
	vals, err := refuteArgs(res.Package, name, sig, args)
	if err != nil {
		return nil, err
	}
	r := &Refutation{Func: name, Call: callString(*fn, vals)}

	// Lean: the requires lines, the result and the ensures lines.
	out, err := runLeanFile(leanDir, leanEvalFile(res, *fn, vals), true)
	if err != nil {
		return nil, err
	}
	lines := map[string]string{}
	for _, l := range strings.Split(out, "\n") {
		if k, v, ok := strings.Cut(l, " "); ok {
			lines[k] = v
		}
	}
	r.Requires = lines["PRE"] == "true"
	if !r.Requires {
		return r, nil
	}
	r.Lean = lines["RESULT"]
	switch {
	case lines["POST"] != "":
		r.Holds = lines["POST"] == "true"
	case lines["PANIC"] != "" || lines["EXIT"] != "":
		r.LeanPanic = true
		r.Holds = fn.MayPanic
		if m, ok := lines["PANIC"]; ok {
			r.Lean = "panic: " + m
		} else {
			r.Lean = "exit " + lines["EXIT"]
		}
	default:
		return nil, fmt.Errorf("lean printed no result:\n%s", out)
	}

	// Go.
	var goTest strings.Builder
	fmt.Fprintf(&goTest, "package %s\n\nimport (\n\t\"bytes\"\n\t\"fmt\"\n\t\"math\"\n\t\"strings\"\n\t\"testing\"\n\t\"time\"\n)\n\n", res.Package.Name())
	goTest.WriteString(goHelpers)
	goTest.WriteString(goShowHelper)
	goTest.WriteString(goRefuteHelper)
	fmt.Fprintf(&goTest, "func TestGo2LeanDiff(t *testing.T) {\n\tgo2leanRefute(func() string {\n%s\t})\n}\n", goCall(*fn, vals))
	goOut, err := runGo(dir, goTest.String())
	if err != nil {
		return nil, err
	}
	if m, ok := goOut[1]; ok {
		r.Go, r.GoPanic = "panic: "+m, true
	} else {
		r.Go = goOut[0]
	}

	if r.Holds {
		return r, nil
	}
	// The theorem: decide evaluates the model in the kernel. If it cannot
	// (most loops), native_decide runs the
	// compiled model, as run-diff does.
	for _, tactic := range []string{"decide", "native_decide"} {
		r.Theorem = theoremFile(res, *fn, vals, r, tactic)
		out, err := runLeanFile(leanDir, r.Theorem, false)
		if err == nil {
			r.Proved, r.Tactic, r.ProofError = true, tactic, ""
			return r, nil
		}
		r.ProofError = out
	}
	return r, nil
}

// refuteArgs reads the arguments of the function. The arguments of a ...
// parameter are its elements, as in a Go call.
func refuteArgs(pkg *types.Package, name string, sig *types.Signature, args []string) ([]value, error) {
	params := allParams(sig)
	var ps []string
	for _, p := range params {
		ps = append(ps, types.TypeString(p.Type(), qualifier))
	}
	n := len(params)
	if sig.Variadic() {
		n--
	}
	if len(args) < n || (!sig.Variadic() && len(args) > n) {
		recv := ""
		if sig.Recv() != nil {
			recv = ", the receiver first"
		}
		return nil, fmt.Errorf("%s takes %d arguments%s (%s), and the command has %d", name, len(params), recv, strings.Join(ps, ", "), len(args))
	}
	var vals []value
	for i, p := range params {
		if !supportedIn(p.Type(), true) {
			return nil, fmt.Errorf("go2lean refute cannot make a value of type %s (parameter %s of %s)", ps[i], p.Name(), name)
		}
		if sig.Variadic() && i == len(params)-1 {
			sl := p.Type().(*types.Slice)
			var es []value
			for _, a := range args[i:] {
				v, err := literal(pkg, a, sl.Elem())
				if err != nil {
					return nil, err
				}
				es = append(es, v)
			}
			vals = append(vals, sliceValue(p.Type(), es))
			continue
		}
		v, err := literal(pkg, args[i], p.Type())
		if err != nil {
			return nil, err
		}
		vals = append(vals, v)
	}
	return vals, nil
}

// goRefuteHelper runs the call: RESULT 0 is its result, and RESULT 1 the
// message of a panic.
const goRefuteHelper = `func go2leanRefute(f func() string) {
	defer func() {
		if r := recover(); r != nil {
			fmt.Printf("RESULT 1 %s\n", go2leanEsc(fmt.Sprint(r)))
		}
	}()
	s := f()
	fmt.Printf("RESULT 0 %s\n", go2leanEsc(s))
}

`

// leanHeader starts a Lean file that imports the model of the package.
func leanHeader(res *translate.Result) string {
	return fmt.Sprintf("import %s\nopen Go2Lean Std.WP\n\nnamespace %s\n", res.GenModule, res.Namespace)
}

// printable tells if the Lean side can print the results of fn.
func printable(fn translate.Func) bool {
	sig := fn.Obj.Type().(*types.Signature)
	for i := 0; i < sig.Results().Len(); i++ {
		rt := sig.Results().At(i).Type()
		if !supported(rt) && !isFloatType(rt) {
			return false
		}
	}
	return true
}

// leanEvalFile is the Lean program that prints, for the inputs: PRE and
// whether the requires lines hold; RESULT and the result; and POST and
// whether the ensures lines hold, or PANIC and the message of a panic.
func leanEvalFile(res *translate.Result, fn translate.Func, vals []value) string {
	var b strings.Builder
	b.WriteString(leanHeader(res))
	b.WriteString(leanStateShow)
	for _, s := range res.Structs {
		if supported(s.Type()) {
			b.WriteString(leanShowInstance(s))
		}
	}
	if len(res.Any) > 0 {
		b.WriteString(leanShowAny(res.Any))
	}
	b.WriteString("\ndef go2leanRefute : IO Unit := do\n")
	vars := make([]value, len(vals))
	for i, v := range vals {
		fmt.Fprintf(&b, "  let %s := %s\n", fn.Params[i], v.leanLit)
		vars[i] = value{leanLit: fn.Params[i]}
	}
	call := fn.Name
	for _, p := range fn.Params {
		call += " " + p
	}
	call = runIO(fn, call)
	fmt.Fprintf(&b, "  IO.println (\"PRE \" ++ toString (decide (%s)))\n", fn.Pre)
	if printable(fn) {
		fmt.Fprintf(&b, "  IO.println (\"RESULT \" ++ %s)\n", leanCall(fn, vars))
	} else {
		fmt.Fprintf(&b, "  IO.println (\"RESULT \" ++ showResult (fun _ => \"(a value that go2lean cannot print)\") (%s))\n", call)
	}
	fmt.Fprintf(&b, "  match %s with\n", call)
	fmt.Fprintf(&b, "  | .ok go2leanR => IO.println (\"POST \" ++ toString (decide ((%s) go2leanR)))\n", fn.Post)
	b.WriteString("  | .error (.panic go2leanM) => IO.println (\"PANIC \" ++ go2leanM)\n")
	b.WriteString("  | .error (.exit go2leanC) => IO.println (\"EXIT \" ++ toString go2leanC)\n")
	fmt.Fprintf(&b, "\nend %s\n\ndef main : IO Unit := %s.go2leanRefute\n", res.Namespace, res.Namespace)
	return b.String()
}

// theoremFile is the Lean file with the theorem that the contract of fn is
// false for the inputs.
func theoremFile(res *translate.Result, fn translate.Func, vals []value, r *Refutation, tactic string) string {
	var b strings.Builder
	fmt.Fprintf(&b, "/-\ngo2lean refute: the contract of %s is false for %s.\n", fn.Name, r.Call)
	fmt.Fprintf(&b, "Lean: %s\nGo:   %s\n", r.Lean, r.Go)
	if tactic == "native_decide" {
		b.WriteString("The proof uses native_decide: it trusts the Lean compiler (the axiom Lean.ofReduceBool).\n")
	}
	b.WriteString("Check it with lake env lean <this file>, in the directory of go.mod.\n-/\n")
	b.WriteString(leanHeader(res))
	lemma := "GoM.not_triple"
	if fn.MayPanic {
		lemma = "GoM.not_triple_mayPanic"
	}
	world := ""
	if fn.Input {
		// A function that reads an input: the contract is false from the
		// world at the start (issue #138).
		lemma = strings.Replace(lemma, "GoM.", "GoIO.", 1)
		world = " {}"
	}
	var lits []string
	for _, v := range vals {
		lits = append(lits, v.leanLit)
	}
	fmt.Fprintf(&b, "\ntheorem %s.refuted : ¬ %s.spec := fun h =>\n  %s (h %s) (by %s)%s (by %s)\n",
		fn.Name, fn.Name, lemma, strings.Join(lits, " "), tactic, world, tactic)
	fmt.Fprintf(&b, "\nend %s\n", res.Namespace)
	return b.String()
}

// runLeanFile runs Lean on src in the Lake project leanDir: with --run if
// run is true. It gives the output; an error is the error of Lean, with
// the output, unless run is false: then the output is the result.
func runLeanFile(leanDir, src string, run bool) (string, error) {
	tmpRoot := filepath.Join(leanDir, ".lake", "go2lean")
	if err := os.MkdirAll(tmpRoot, 0o755); err != nil {
		return "", err
	}
	tmp, err := os.MkdirTemp(tmpRoot, "refute")
	if err != nil {
		return "", err
	}
	defer os.RemoveAll(tmp)
	file := filepath.Join(tmp, "Refute.lean")
	if err := os.WriteFile(file, []byte(src), 0o644); err != nil {
		return "", err
	}
	args := []string{"env", "lean", file}
	if run {
		args = []string{"env", "lean", "--run", file}
	}
	cmd := exec.Command("lake", args...)
	cmd.Dir = leanDir
	out, err := cmd.CombinedOutput()
	if err != nil && run {
		return "", fmt.Errorf("lean: %v\n%s", err, strings.ReplaceAll(string(out), file, "Refute.lean"))
	}
	return strings.ReplaceAll(string(out), file, "Refute.lean"), err
}

// Print writes the result.
func (r *Refutation) Print(w io.Writer) {
	fmt.Fprintf(w, "%s\n", r.Call)
	if !r.Requires {
		fmt.Fprintf(w, "  The input does not meet the requires lines of %s: it is not a counterexample.\n", r.Func)
		return
	}
	fmt.Fprintf(w, "  Lean: %s\n", r.Lean)
	fmt.Fprintf(w, "  Go:   %s\n", r.Go)
	if r.Lean != r.Go && !same(r.Go, r.Lean) && !(r.LeanPanic && r.GoPanic) {
		fmt.Fprintf(w, "  The model and Go give different results: run go2lean run-diff on the package.\n")
	}
	switch {
	case r.Holds && r.LeanPanic:
		fmt.Fprintf(w, "  The model panics, and the contract permits it (//lean:may_panic): the input is not a counterexample.\n")
	case r.Holds:
		fmt.Fprintf(w, "  The contract of %s holds for this input: it is not a counterexample.\n", r.Func)
	case r.Proved:
		how := "decide"
		if r.Tactic == "native_decide" {
			how = "native_decide (it trusts the Lean compiler)"
		}
		fmt.Fprintf(w, "  The contract of %s is false for this input: Lean proved %s.refuted : ¬ %s.spec, by %s.\n", r.Func, r.Func, r.Func, how)
	default:
		fmt.Fprintf(w, "  The model shows that the contract of %s is false for this input, but Lean did not prove it:\n%s", r.Func, indent(r.ProofError))
	}
}

func indent(s string) string {
	var b strings.Builder
	for _, l := range strings.Split(strings.TrimRight(s, "\n"), "\n") {
		b.WriteString("    " + l + "\n")
	}
	return b.String()
}
