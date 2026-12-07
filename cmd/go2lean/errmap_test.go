package main

import (
	"os"
	"path/filepath"
	"strings"
	"testing"
)

func TestGoPositions(t *testing.T) {
	dir := t.TempDir()
	write := func(p, s string) {
		p = filepath.Join(dir, p)
		if err := os.MkdirAll(filepath.Dir(p), 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(p, []byte(s), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	write("V/Gen/M.lean", "namespace V.M\n\n/-- `func F(x int) int` (m.go:7) -/\ndef F (x : Int64) : GoM Int64 := do\n  return x\n")
	write("V/Proofs/M.lean", "import V.Gen.M\n\ntheorem F.correct : F.spec := by\n  intro x\n  go_verify [F]\n")
	out := "✖ [3/4] Building V.Proofs.M\nerror: V/Proofs/M.lean:5:2: go_verify could not prove this condition.\nerror: build failed\n"
	got := goPositions(dir, out)
	if len(got) != 1 || !strings.HasPrefix(got[0], "m.go:7: F: the proof of its contract failed") {
		t.Errorf("goPositions = %q", got)
	}
}
