package translate

import (
	"os"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

func TestGolden(t *testing.T) {
	golden.Run(t, "testdata", func(src []byte) (string, error) {
		res, err := Sources(map[string][]byte{"input.go": src}, Options{Root: "Test"})
		if err != nil {
			return "", err
		}
		return res.Gen, nil
	})
}

// TestExamplesUpToDate checks that the Lean models in lean/Examples/Gen are
// the output of the translator for the Go examples. Run
// `go run ./cmd/go2lean gen -root Examples examples/<dir>` to update one.
func TestExamplesUpToDate(t *testing.T) {
	root := filepath.Join("..", "..")
	dirs, err := os.ReadDir(filepath.Join(root, "examples"))
	if err != nil {
		t.Fatal(err)
	}
	n := 0
	// pooldeadlock has a deadlock on purpose, so its safety proof is false:
	// it is not in the Lean project. internal/explore tests it.
	skip := map[string]bool{"pooldeadlock": true}
	for _, d := range dirs {
		if skip[d.Name()] {
			continue
		}
		dir := filepath.Join(root, "examples", d.Name())
		res, err := Dir(dir, Options{Root: "Examples"})
		if err != nil {
			// Examples that need later milestones are modelled by hand.
			t.Logf("%s: not translated: %v", d.Name(), strings.Split(err.Error(), "\n")[0])
			continue
		}
		n++
		want, err := os.ReadFile(filepath.Join(root, "lean", "Examples", "Gen", res.Module+".lean"))
		if err != nil {
			t.Errorf("%s: %v", d.Name(), err)
			continue
		}
		if string(want) != res.Gen {
			t.Errorf("lean/Examples/Gen/%s.lean is not up to date; run go2lean gen -root Examples examples/%s", res.Module, d.Name())
		}
	}
	if n == 0 {
		t.Error("no example was translated")
	}
}

func TestProofFile(t *testing.T) {
	res := &Result{Module: "M", Namespace: "R.M", Funcs: []Func{{Name: "F", Params: []string{"x"}}, {Name: "G"}}}
	first := ProofFile(res, "R", "")
	for _, s := range []string{"import R.Gen.M", "theorem F.correct : F.spec := by\n  intro x\n  go_verify [F]", "theorem G.correct", "go_spec G.correct", "end R.M"} {
		if !strings.Contains(first, s) {
			t.Errorf("new proof file has no %q:\n%s", s, first)
		}
	}
	// A proof that a person wrote stays, and a new function gets a stub.
	edited := strings.Replace(first, "  go_verify [F]", "  my_proof", 1)
	res.Funcs = append(res.Funcs, Func{Name: "H"})
	second := ProofFile(res, "R", edited)
	if !strings.Contains(second, "  my_proof") || !strings.Contains(second, "theorem H.correct") {
		t.Errorf("proof file after a new function:\n%s", second)
	}
	if strings.Index(second, "theorem H.correct") > strings.LastIndex(second, "end R.M") {
		t.Errorf("the new stub is after the end of the namespace:\n%s", second)
	}
	if ProofFile(res, "R", second) != second {
		t.Error("ProofFile changed a file that has all the proofs")
	}
}
