package translate

import (
	"os"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestSystemStartup translates the commands of testdata/sysstartup: a
// //lean:system main is rejected if the code that Go runs before it can wait,
// panic, go on forever or start a goroutine (issue #1424). In ok it cannot, and
// in sys the //lean:system function is not main. Run with -update to write the
// expected files.
func TestSystemStartup(t *testing.T) {
	root := filepath.Join("testdata", "sysstartup")
	entries, err := os.ReadDir(root)
	if err != nil {
		t.Fatal(err)
	}
	for _, e := range entries {
		switch e.Name() {
		case "go.mod", "lib", "mid", "oklib", "other": // imported by the commands
			continue
		}
		t.Run(e.Name(), func(t *testing.T) {
			dir := filepath.Join(root, e.Name())
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
