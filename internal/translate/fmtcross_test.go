package translate

import (
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// TestFmtCross translates the packages of testdata/fmtcross, which give
// values to package a, which prints them (issue #667): a value whose
// String or Error is not pure is rejected where it crosses into a, whose fmt
// guard does not see its type. The String and Error methods of package
// typs and iface are judged in the translation of their own package
// (issue #731): depok gives a pure one to a, and depbad the ones that are
// not pure, also one that calls an interface method. Run with -update to
// write the expected files.
func TestFmtCross(t *testing.T) {
	for _, pkg := range []string{"show", "more", "ok", "depok", "depbad"} {
		t.Run(pkg, func(t *testing.T) {
			dir := filepath.Join("testdata", "fmtcross", pkg)
			var gen string
			res, err := Dir(dir, Options{})
			if err == nil {
				gen = res.Gen
			}
			golden.Check(t, dir, gen, err)
		})
	}
}
