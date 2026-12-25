package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// A trusted function that gives a node to a function of another package, which can
// give back the address of a place in it (issue #1095). Run with -update to write the
// expected file.
func TestHeapNameDep(t *testing.T) {
	dir := filepath.Join("testdata", "heapnamedep", "use")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
