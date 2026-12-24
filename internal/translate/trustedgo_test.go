package translate

import (
	"go/version"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// TestTargetWaitGroupGo checks which goroutines of w.Go (Go 1.25) of a
// //lean:trusted function go2lean sees the wait of (issue #906). It needs
// go/types of Go 1.25: the unicode-target job of CI, which runs TestTarget with
// the target Go, does not skip it.
func TestTargetWaitGroupGo(t *testing.T) {
	if version.Compare(runtime.Version(), "go1.25") < 0 {
		t.Skipf("sync.WaitGroup.Go needs Go 1.25, and this is %s", runtime.Version())
	}
	const start = "var w sync.WaitGroup; w.Go(func() { s[0] = 7 }); "
	const late = "can write the memory of its parameter s after it returns"
	for _, tc := range []struct {
		body, wantErr string
	}{
		{start + "w.Wait()", ""},
		{"w := &sync.WaitGroup{}; w.Go(func() { s[0] = 7 }); w.Wait()", ""},
		{"var w sync.WaitGroup; for i := range s { w.Go(func() { s[i] = 7 }) }; w.Wait()", ""},
		// Another use of the group can let Wait return too early.
		{start + "w.Done(); w.Wait()", late},
		{start + "w.Add(-1); w.Wait()", late},
		{start + "f := w.Done; f(); w.Wait()", late},
		{start + "p := &w; p.Done(); w.Wait()", late},
		{"w := p; w.Go(func() { s[0] = 7 }); p.Done(); w.Wait()", late},
		// The body does not wait, or not on each path.
		{start, late},
		{"var w sync.WaitGroup; w.Wait(); w.Go(func() { s[0] = 7 })", late},
		{start + "if len(s) > 1 { return }; w.Wait()", late},
		{start + "if len(s) > 1 { w.Wait() }", late},
		{start + "go func() { w.Wait() }()", late},
	} {
		dir := t.TempDir()
		src := "package p\n\nimport \"sync\"\n\nvar p *sync.WaitGroup\n\n//lean:trusted\nfunc F(s []int) { " + tc.body + " }\n"
		for name, text := range map[string]string{"go.mod": "module p\n\ngo 1.25\n", "p.go": src} {
			if err := os.WriteFile(filepath.Join(dir, name), []byte(text), 0o644); err != nil {
				t.Fatal(err)
			}
		}
		_, err := Dir(dir, Options{})
		if tc.wantErr == "" && err != nil || tc.wantErr != "" && (err == nil || !strings.Contains(err.Error(), tc.wantErr)) {
			t.Errorf("%s: error = %v, want %q", tc.body, err, tc.wantErr)
		}
	}
}
