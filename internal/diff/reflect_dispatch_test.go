package diff

import (
	"path/filepath"
	"strings"
	"testing"
)

// TestReflectDispatch runs the read-only reflect metadata of
// testdata/reflectmeta in Go and in the model (issue #620). The functions
// observe ValueOf and TypeOf of every predeclared type and of unnamed
// pointers, slices, arrays and maps of them, typed nils, the invalid Value and
// the nil Type (which panic in Value.Type and in every Type method), the
// default types of constants, Type equality, Kind constants and Kind.String.
// A panic is a result: Go and the model must both panic.
func TestReflectDispatch(t *testing.T) {
	t.Parallel()
	const cases = 20
	rep, err := Run(filepath.Join("testdata", "reflectmeta"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if rep.Calls < 40*cases {
		t.Errorf("%d calls: too few functions ran (skipped %v)", rep.Calls, rep.Skipped)
	}
	// The helpers that take a reflect.Value or reflect.Type have no inputs:
	// they are called by the exported functions.
	helpers := map[string]bool{"valueText": true, "typeText": true, "pass": true, "passType": true}
	for _, name := range rep.Skipped {
		if !helpers[name] {
			t.Errorf("%s was skipped, not compared", name)
		}
	}
	if len(rep.Failed)+len(rep.Unknown) != 0 {
		t.Errorf("not every function was compared: failed %v, unknown %v", rep.Failed, rep.Unknown)
	}
	for _, m := range rep.Mismatches {
		t.Errorf("%s: Go %s, Lean %s", m.Call, m.Go, m.Lean)
	}
	for _, name := range []string{"reflectValueOf", "reflectTypeOf", "reflectValueIsValid", "reflectValueKind", "reflectValueType", "reflectTypeKind", "reflectTypeName", "reflectTypeString", "reflectKindString"} {
		found := false
		for model, c := range rep.Coverage {
			if strings.HasSuffix(model, "."+name) && c.Compared > 0 {
				found = true
			}
		}
		if !found {
			t.Errorf("Std.%s: no comparison in the coverage %v", name, rep.Coverage)
		}
	}
}
