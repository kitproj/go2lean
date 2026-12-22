package translate

import (
	"errors"
	"go/types"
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
// not pure; deplocal prints them itself, so each reason is the one of the
// method. iface.Code is pure for its own package only. Run with -update to
// write the expected files.
func TestFmtCross(t *testing.T) {
	for _, pkg := range []string{"show", "more", "ok", "depok", "depbad", "depwrap", "deplocal", "localtype", "localiface", "tupdep"} {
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

// TestFmtImpurity checks that a method that the model of its package does not
// decide is not pure (issue #731): only a method that is kept and has the
// reason "" is pure.
func TestFmtImpurity(t *testing.T) {
	pkg := types.NewPackage("example.com/p", "p")
	n := types.NewNamed(types.NewTypeName(0, pkg, "T", nil), types.Typ[types.Int], nil)
	res := types.NewTuple(types.NewVar(0, pkg, "", types.Typ[types.String]))
	fn := types.NewFunc(0, pkg, "String", types.NewSignatureType(types.NewVar(0, pkg, "x", n), nil, nil, nil, res, false))
	kept := map[string]bool{"T.String": true}
	for _, c := range []struct {
		name string
		m    depModel
		want string
	}{
		{"pure", depModel{kept: kept, impure: map[string]string{"T.String": ""}}, ""},
		{"not pure", depModel{kept: kept, impure: map[string]string{"T.String": "it writes"}}, "it writes"},
		{"not decided", depModel{kept: kept, impure: map[string]string{"U.String": ""}}, "package example.com/p does not say if it is pure"},
		{"left out", depModel{why: map[string]string{"T.String": "why"}, impure: map[string]string{"T.String": ""}}, "the model of package example.com/p leaves it out (why)"},
		{"not in the model", depModel{impure: map[string]string{"T.String": ""}}, "the model of package example.com/p leaves it out"},
		{"no model", depModel{err: errors.New("no"), kept: kept, impure: map[string]string{"T.String": ""}}, "its package example.com/p does not translate"},
	} {
		if got := c.m.fmtImpurity(fn); got != c.want {
			t.Errorf("%s: got %q, want %q", c.name, got, c.want)
		}
	}
}
