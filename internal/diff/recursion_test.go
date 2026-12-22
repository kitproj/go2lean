package diff

import (
	"maps"
	"path/filepath"
	"regexp"
	"slices"
	"strconv"
	"strings"
	"testing"

	"github.com/kitproj/go2lean/internal/translate"
)

// The model of a recursive function does what Go does while its
// //lean:decreases measure gets smaller. For a call where it does not (Wrong,
// and Never below 0), the model says that it does not know, and never gives
// a value (issue #797).
func TestRecursion(t *testing.T) {
	t.Parallel()
	const cases = 40
	r, err := Run(filepath.Join("testdata", "recursion"), Options{LeanDir: needLean(t), Cases: cases, Seed: 1})
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	if r.Calls != 15*cases || !slices.Equal(r.Skipped, []string{"tally.add"}) {
		t.Errorf("%d calls, skipped %v", r.Calls, r.Skipped)
	}
	unknown := map[string]int{}
	for _, u := range r.Unknown {
		name, _, _ := strings.Cut(u.Call, "(")
		unknown[name]++
		if u.Lean != "panic" || !slices.Equal(u.Placeholders, []string{name + ".notDecreasing"}) {
			t.Errorf("unexpected unknown: %+v", u)
		}
		if name == "Never" && u.Go != "fatal" || name == "Wrong" && u.Go != "5" {
			t.Errorf("unexpected result of Go: %+v", u)
		}
	}
	if len(unknown) != 2 || unknown["Wrong"] == 0 || unknown["Never"] == 0 {
		t.Errorf("unknown calls %v, want only of Wrong and Never", unknown)
	}
}

// The default proof of a recursive function whose measure gets smaller
// builds, and that of one whose measure does not fails: the measure is an
// obligation of the proof (issue #797).
func TestRecursionProof(t *testing.T) {
	t.Parallel()
	lean, err := filepath.Abs(needLean(t))
	if err != nil {
		t.Fatal(err)
	}
	res, err := translate.Dir(filepath.Join("testdata", "recursionproof"), translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	proofs := translate.ProofFile(res, "")
	proofs = strings.Replace(proofs, "import "+res.GenModule+"\n", "", 1)
	src := res.Gen + "\nset_option experimental.vcgen true\n" + proofs
	out, err := runLeanFile(lean, src, false)
	if err == nil {
		t.Fatal("each proof builds")
	}
	// The theorem of each error.
	lines := strings.Split(src, "\n")
	failed := map[string]bool{}
	for _, m := range regexp.MustCompile(`(?m)^Refute\.lean:(\d+):\d+: error`).FindAllStringSubmatch(out, -1) {
		n, _ := strconv.Atoi(m[1])
		name := ""
		for _, l := range lines[:n] {
			if rest, ok := strings.CutPrefix(l, "theorem "); ok {
				name, _, _ = strings.Cut(rest, ".")
			}
		}
		failed[name] = true
	}
	got := slices.Sorted(maps.Keys(failed))
	if want := []string{"BadA", "BadBelow", "BadLiteral", "BadSame", "BadUp"}; !slices.Equal(got, want) {
		t.Errorf("the proofs of %v fail, want %v\n%s", got, want, out)
	}
}
