package heap

import (
	"os"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// TestTranslated checks that heap_translated.lean is the output of the
// translator for this package (issue #90): go2lean translates the list and
// the cache now, and the proofs of heap_verify.lean are about this model.
// Run with GO2LEAN_UPDATE=1 to write it.
func TestTranslated(t *testing.T) {
	res, err := translate.Dir(".", translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	const file = "heap_translated.lean"
	if os.Getenv("GO2LEAN_UPDATE") != "" {
		if err := os.WriteFile(file, []byte(res.Gen), 0o644); err != nil {
			t.Fatal(err)
		}
	}
	want, err := os.ReadFile(file)
	if err != nil {
		t.Fatal(err)
	}
	if string(want) != res.Gen {
		t.Errorf("%s is not the output of the translator; run GO2LEAN_UPDATE=1 go test ./spike/heap/ -run TestTranslated", file)
	}
}
