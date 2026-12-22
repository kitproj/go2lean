package diff

import (
	"fmt"
	"path/filepath"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/diff/testdata/flagvar"
	"github.com/kitproj/go2lean/internal/translate"
)

func TestFlagVar(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "flagvar"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	var src strings.Builder
	src.WriteString(res.Gen)
	fmt.Fprintf(&src, "\nopen %s\n\ndef main : IO Unit := do\n", res.Namespace)
	for i, args := range [][]string{
		nil,
		{"-name="},
		{"-name", "second"},
		{"--name=second", "-name=last", "-other=changed"},
		{"-name=second", "-unknown"},
		{"-name=second", "-help"},
		{"-name"},
		{"-name=-help"},
		{"--", "-name=ignored"},
		{"-name=\xff"},
	} {
		initial := "first\xff"
		name, def, other, count, ok, help := flagvar.Observe(args, initial)
		var argv []string
		for _, arg := range args {
			argv = append(argv, stringValue(arg).leanLit)
		}
		fmt.Fprintf(&src, `  let .ok (a, b, c, n, ok, help) := Observe (.ofList [%s]) %s
    | throw (IO.userError "flag.Var case %d panicked")
  unless (a, b, c, n, ok, help) == (%s, %s, %s, %d, %t, %t) do
    throw (IO.userError "flag.Var case %d differed from Go")
`, strings.Join(argv, ", "), stringValue(initial).leanLit, i, stringValue(name).leanLit,
			stringValue(def).leanLit, stringValue(other).leanLit, count, ok, help, i)
	}
	src.WriteString("  pure ()\n")
	if out, err := runLeanFile(lean, src.String(), true); err != nil {
		t.Fatalf("%v\n%s", err, out)
	}
}
