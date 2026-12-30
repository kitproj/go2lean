package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestHeapRetypeDep checks that a node does not get a marked type of another package
// (issue #1167). That type is not marked for this package, so the result is plain memory.
func TestHeapRetypeDep(t *testing.T) {
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\n//lean:heap\ntype D struct{ N int }\n",
		"p/p.go": `package p

import (
	"reflect"

	"m/dep"
)

//lean:heap
type P struct{ N int }

//lean:trusted
//lean:ensures true
func T(p *P) *dep.D { return reflect.ValueOf(p).Convert(reflect.TypeOf((*dep.D)(nil))).Interface().(*dep.D) }
`,
	})
	_, err := Dir(filepath.Join(dir, "p"), Options{})
	if err == nil || !strings.Contains(err.Error(), "T gives a //lean:heap node to") {
		t.Errorf("error = %v", err)
	}
}
