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

// A call that reaches a recursive call whose measure does not get smaller is
// unknown, also through a function that only calls the recursive one: it is
// not a difference, and it does not count as an agreement.
func TestRecursionWrappers(t *testing.T) {
	t.Parallel()
	dir := filepath.Join("testdata", "recursionwrap")
	opts := Options{LeanDir: needLean(t), Cases: 40, Seed: 1}
	r, err := Run(dir, opts)
	if err != nil {
		t.Fatal(err)
	}
	if len(r.Failed)+len(r.Mismatches)+len(r.Skipped) != 0 {
		t.Fatalf("unexpected results: %+v", r)
	}
	got := map[string]int{}
	for _, u := range r.Unknown {
		got[u.Call]++
	}
	// The recursion stops for an argument below 5, and in each call of a
	// function whose name starts with Once.
	res, err := translate.Dir(dir, translate.Options{})
	if err != nil {
		t.Fatal(err)
	}
	testPkgMu.Lock()
	calls, _, _ := makeCalls(res, opts, "")
	testPkgMu.Unlock()
	if len(calls) != r.Calls {
		t.Fatalf("%d calls, want %d", r.Calls, len(calls))
	}
	want := map[string]int{}
	for _, c := range calls {
		stops := strings.HasPrefix(c.fn.Name, "Once")
		if !stops {
			n, err := strconv.Atoi(strings.Trim(c.args[0].show, "{}"))
			if err != nil {
				t.Fatal(err)
			}
			stops = n < 5
		}
		if stops {
			want[callString(c.fn, c.args)]++
		}
	}
	for call := range maps.Keys(want) {
		if got[call] != want[call] {
			t.Errorf("%s: %d unknown calls, want %d", call, got[call], want[call])
		}
	}
	for call := range maps.Keys(got) {
		if want[call] == 0 {
			t.Errorf("%s is unknown, but its measure gets smaller", call)
		}
	}
}

// The mark of a recursion in another package can come once, at the first
// call: a later call where the model stops can have stopped there, and one
// that returns did not.
func TestOnceStopsOtherPackage(t *testing.T) {
	o := newOnceStops(&translate.Result{}, map[string]string{"F": "def F (n : Int64) : GoM Int64 := lib.G"})
	if got := o.of("F", "panic", []string{"G.notDecreasing", "readerBytes"}); len(got) != 0 {
		t.Errorf("the first call: %v", got)
	}
	if got := o.of("F", "panic", nil); !slices.Equal(got, []string{"G.notDecreasing"}) {
		t.Errorf("a later call that stops: %v", got)
	}
	if got := o.of("F", "7", nil); len(got) != 0 {
		t.Errorf("a later call that returns: %v", got)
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
