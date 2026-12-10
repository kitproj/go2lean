package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestSharedLock checks issue #147: memory that a mutex guards, behind a
// pointer or in a slice, can change between an Unlock and the next Lock,
// because another goroutine can take the lock in between. So a proof must
// not equate two reads in two critical sections. Each function of
// testdata/sharedlock with "false in Go" has such a contract. Before the fix,
// a mutex had no state, the functions ran in GoM, and each contract held in
// the model; go_verify proved all but Old (Twice is the example of the
// issue). Now a Lock or an RLock of a
// mutex in a struct behind a pointer gives the struct a value of a new tick
// of the world (Std.lockSharedPtr, Std.lockShared, in GoIO), and go_verify
// with the models unfolded cannot prove the contract; it still proves that
// each function does not panic, so the failure is the contract and not the
// model. Section (reads and a write in one critical section), Loop (a lock
// in a loop) and LocalLock (a mutex that no other goroutine can reach) keep
// their proofs.
func TestSharedLock(t *testing.T) {
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "sharedlock"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	models := "Std.lockShared, Std.lockSharedPtr, World.fresh"
	var ok strings.Builder
	ok.WriteString(res.Gen)
	fmt.Fprintf(&ok, "\nnamespace %s\n", res.Namespace)
	unsound := map[string]bool{"S.Twice": true, "S.WriteRead": true, "S.GetTwice": true, "S.Old": true,
		"S.RTwice": true, "S.Deep": true, "Elems": true}
	sound := map[string]bool{"S.Section": true, "LocalLock": true, "S.Loop": true}
	seen := map[string]bool{}
	for _, fn := range res.Funcs {
		intro := "  intro " + strings.Join(fn.Params, " ") + "\n"
		binders := " " + strings.Join(fn.Params, " ")
		switch {
		case sound[fn.Name]:
			seen[fn.Name] = true
			fmt.Fprintf(&ok, "\ntheorem %s.correct : %s.spec := by\n%s  go_verify [%s]\n", fn.Name, fn.Name, intro, fn.Name)
			if fn.Name == "LocalLock" && fn.Input {
				t.Errorf("LocalLock runs in GoIO: its mutex is local")
			}
		case unsound[fn.Name]:
			seen[fn.Name] = true
			if !fn.Input {
				t.Errorf("%s does not run in GoIO", fn.Name)
				continue
			}
			unfold := fn.Name + ", " + models
			if fn.Name == "S.GetTwice" || fn.Name == "S.Old" {
				unfold += ", S.Get"
			}
			// The function does not panic, for each world and each value of the
			// shared memory.
			fmt.Fprintf(&ok, "\ntheorem %s.noPanic : ∀%s, ⦃ fun _ => True ⦄ %s%s ⦃ fun _ _ => True ⦄ := by\n%s  go_verify [%s]\n",
				fn.Name, binders, fn.Name, binders, intro, unfold)
			// The contract has no proof.
			src := res.Gen + fmt.Sprintf("\nnamespace %s\n\ntheorem %s.same : %s.spec := by\n%s  go_verify [%s]\n\nend %s\n",
				res.Namespace, fn.Name, fn.Name, intro, unfold, res.Namespace)
			out, err := runLeanFile(lean, src, false)
			if err == nil {
				t.Errorf("%s: Lean proved the contract, which is false in Go when another goroutine writes:\n%s", fn.Name, out)
				continue
			}
			if !strings.Contains(out, "go_verify could not prove this condition") {
				t.Errorf("%s: Lean failed, but not in the proof:\n%s", fn.Name, out)
			}
		}
	}
	for name := range unsound {
		if !seen[name] {
			t.Errorf("no function %s", name)
		}
	}
	for name := range sound {
		if !seen[name] {
			t.Errorf("no function %s", name)
		}
	}
	fmt.Fprintf(&ok, "\nend %s\n", res.Namespace)
	if out, err := runLeanFile(lean, ok.String(), false); err != nil {
		t.Errorf("Lean did not prove that the functions do not panic, or the contracts of Section, Loop and LocalLock: %v\n%s", err, out)
	}
}

// TestSharedLockRuns runs the differential test on testdata/sharedlock: with
// one goroutine, the compiled model of Std.lockSharedPtr is the value that
// the goroutine knows, so the model gives what Go gives.
func TestSharedLockRuns(t *testing.T) {
	lean := needLean(t)
	rep, err := Run(filepath.Join("testdata", "sharedlock"), Options{LeanDir: lean, Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls == 0 {
		t.Fatal("no calls")
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	t.Logf("%d calls, skipped %v", rep.Calls, rep.Skipped)
}
