package translate

import (
	"os"
	"regexp"
	"strings"
	"testing"
)

// TestTargetMatchesTables: the target in toolchain.go is the version of the
// tables of the copy of unicode (std/unicode/tables.go), and the documents
// that state it say the same.
func TestTargetMatchesTables(t *testing.T) {
	src, err := os.ReadFile("../../std/unicode/tables.go")
	if err != nil {
		t.Fatal(err)
	}
	m := regexp.MustCompile(`const tablesVersion = "([^"]+)"`).FindSubmatch(src)
	if m == nil || string(m[1]) != TargetUnicode {
		t.Fatalf("tablesVersion is %s, TargetUnicode is %s: change both, and the docs", m, TargetUnicode)
	}
	for _, f := range []string{"../../docs/trust.md", "../../docs/subset.md"} {
		b, err := os.ReadFile(f)
		if err != nil {
			t.Fatal(err)
		}
		for _, want := range []string{"Go " + TargetGo, "Unicode " + TargetUnicode} {
			if !strings.Contains(string(b), want) {
				t.Errorf("%s does not say %q", f, want)
			}
		}
	}
}

func TestUnicodeUses(t *testing.T) {
	gen := "x := Std.stringsToLower s\ny := Go2Lean.Unicode.IsPrint r\nz := Std.strconvQuoteRune r\nw := Std.stringsToLower t\nq := Std.stringsIndex a b"
	got := strings.Join(UnicodeUses(gen), " ")
	want := "Std.strconvQuoteRune Std.stringsToLower Unicode.IsPrint"
	if got != want {
		t.Fatalf("got %q, want %q", got, want)
	}
	if len(UnicodeUses("Std.stringsIndex a b")) != 0 || AssumptionNote(nil) != "" {
		t.Fatal("a model that reads no tables has no assumption")
	}
	if !strings.Contains(AssumptionNote([]string{"x"}), TargetUnicode) {
		t.Fatal("the note names the version")
	}
}

func TestToolchainMatches(t *testing.T) {
	if (Toolchain{Unicode: ""}).Matches() || (Toolchain{Unicode: "15.0.0"}).Matches() || !(Toolchain{Unicode: TargetUnicode}).Matches() {
		t.Fatal("Matches compares with the target; unknown is not a match")
	}
	if tc := FindToolchain("."); tc.Go == "" || tc.Unicode == "" {
		t.Fatalf("the go command gives %+v", tc)
	}
}
