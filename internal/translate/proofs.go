package translate

import (
	"fmt"
	"strings"
)

// ProofStub gives the default proof of the contract of one function.
func ProofStub(fn Func) string {
	var b strings.Builder
	fmt.Fprintf(&b, "theorem %s.correct : %s.spec := by\n", fn.Name, fn.Name)
	if len(fn.Params) > 0 {
		fmt.Fprintf(&b, "  intro %s\n", strings.Join(fn.Params, " "))
	}
	fmt.Fprintf(&b, "  go_verify [%s]\n", fn.Name)
	fmt.Fprintf(&b, "go_spec %s.correct\n", fn.Name)
	return b.String()
}

// SystemProofStub gives the proof that a concurrent program does not
// deadlock or panic: the Lean kernel computes the check of all its reachable
// states (see lean/Go2Lean/Conc.lean).
func SystemProofStub(name string) string {
	return fmt.Sprintf("set_option maxRecDepth 100000 in\n"+
		"/-- No reachable state of the program that %s starts is deadlocked or panicked. -/\n"+
		"theorem %s.safe : Conc.Safe %s.system :=\n  Conc.check_sound _ 100000 (by decide +kernel)\n", name, name, name)
}

// ProofFile gives the content of the proof file of a package. existing is
// the current content, or "" if there is no file. ProofFile adds a stub for
// each function that has no theorem F.correct, before the end of the
// namespace. It does not change other text: the proofs belong to the person
// who writes them.
func ProofFile(res *Result, root, existing string) string {
	var missing []string
	for _, sys := range res.Systems {
		if !strings.Contains(existing, "theorem "+sys+".safe ") {
			missing = append(missing, SystemProofStub(sys))
		}
	}
	for _, fn := range res.Funcs {
		if fn.Trusted {
			continue // the generated file has the axiom
		}
		if !strings.Contains(existing, "theorem "+fn.Name+".correct ") {
			missing = append(missing, ProofStub(fn))
		}
	}
	if existing == "" {
		var b strings.Builder
		fmt.Fprintf(&b, "/-\nProofs of the contracts in %s.\n\n", res.Module)
		b.WriteString("go2lean made this file. `go2lean gen` adds a proof for each new\nfunction; it does not change the proofs that are here.\n-/\n")
		fmt.Fprintf(&b, "import %s.Gen.%s\n", root, res.Module)
		// The proofs of the other packages register their contracts.
		for _, d := range res.Deps {
			fmt.Fprintf(&b, "import %s.Proofs.%s\n", root, d)
		}
		fmt.Fprintf(&b, "\nopen Go2Lean Std.WP\n\nnamespace %s\n", res.Namespace)
		for _, m := range missing {
			b.WriteString("\n" + m)
		}
		fmt.Fprintf(&b, "\nend %s\n", res.Namespace)
		return b.String()
	}
	// An import of the proofs of a package that the code calls now.
	for _, d := range res.Deps {
		imp := "import " + root + ".Proofs." + d + "\n"
		if !strings.Contains(existing, imp) {
			genImp := "import " + root + ".Gen." + res.Module + "\n"
			existing = strings.Replace(existing, genImp, genImp+imp, 1)
		}
	}
	if len(missing) == 0 {
		return existing
	}
	add := "\n" + strings.Join(missing, "\n")
	end := "end " + res.Namespace
	if i := strings.LastIndex(existing, end); i >= 0 {
		return existing[:i] + strings.TrimPrefix(add, "\n") + "\n" + existing[i:]
	}
	return existing + add
}
