package diff

import (
	"fmt"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// Supply only the prefix observed in Go as the opaque stack input. The
// model must reproduce the count and every word, including the old tail.
func TestRuntimeCallers(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString("import Go2Lean.Host\nopen Go2Lean\n")
	list := func(xs []uintptr) string { return strings.ReplaceAll(fmt.Sprint(xs), " ", ", ") }
	check := func(skip int, before, frames, after []uintptr, n int) {
		fmt.Fprintf(&src, `
example (h : callerPCs 7 (%d) = Slice.ofList %s) :
    (Std.runtimeCallers (%d) (Slice.ofList %s)).run { tick := 7 } =
      .ok (((%d : Int64), Slice.ofList %s), { tick := 8 }) := by
  rw [Std.runtimeCallers_run, h]
  rfl
`, skip, list(frames), skip, list(before), n, list(after))
	}
	for _, size := range []int{0, 1, 3, 16} {
		for _, skip := range []int{-1, 0, 2, 1000000} {
			pcs := make([]uintptr, size)
			for i := range pcs {
				pcs[i] = uintptr(100 + i)
			}
			before := append([]uintptr(nil), pcs...)
			n := runtime.Callers(skip, pcs)
			check(skip, before, pcs[:n], pcs, n)
		}
	}
	// More frames than fit. Go never exposes the rest to the caller.
	check(0, []uintptr{42}, []uintptr{5, 6}, []uintptr{5}, 1)
	if out, err := runLeanFile(lean, src.String(), false); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
