package diff

import (
	"path/filepath"
	"testing"
)

// TestCallDepth runs the differential test on functions that keep the old value of an entry or an
// element, and call a function that replaces it.
func TestCallDepth(t *testing.T) {
	t.Parallel()
	rep, err := Run(filepath.Join("testdata", "calldepth"), Options{LeanDir: needLean(t), Cases: 30, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	if rep.Calls < 100 {
		t.Errorf("only %d calls", rep.Calls)
	}
}
