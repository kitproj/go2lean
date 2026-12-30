package translate

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestTrustedLibraryValue has a trusted function that gives a //lean:heap node to a function
// value, and tells if the value can be a function of the standard library, or of a package that
// this one does not see. Then the model knows nothing of the node after the call (issue #1166).
func TestTrustedLibraryValue(t *testing.T) {
	const head = "\n//lean:heap\ntype P struct{ N int }\n\n//lean:trusted\n//lean:requires p != nil\n//lean:ensures true\nfunc T(p *P) { f := own; f(p) }\n\nfunc own(any) error { return nil }\n"
	dir := writeFiles(t, map[string]string{
		"go.mod":   "module m\n\ngo 1.24\n",
		"dep/d.go": "package dep\n\nfunc N() int { return 1 }\n",
		"p/p.go":   "package p\n" + head,
		"q/q.go":   "package q\n\nimport \"encoding/json\"\n\nvar _ = json.NewDecoder(nil).Decode\n" + head,
		"r/r.go":   "package r\n\nimport \"m/dep\"\n\nvar _ = dep.N()\n" + head,
		"s/s.go":   "package s\n\nimport \"strconv\"\n\nvar _ = strconv.Itoa\n" + head,
	})
	for p, lib := range map[string]bool{"p": false, "q": true, "r": true, "s": false} {
		b, err := Dir(filepath.Join(dir, p), Options{})
		if err != nil {
			t.Errorf("%s: %v", p, err)
			continue
		}
		if got := strings.Contains(b.Gen, "HeapM"); got != lib {
			t.Errorf("%s: the model of T can change the node: %v, want %v", p, got, lib)
		}
	}
}
