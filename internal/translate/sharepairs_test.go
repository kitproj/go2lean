package translate

import (
	"go/token"
	"go/types"
	"path/filepath"
	"testing"

	"github.com/kitproj/go2lean/internal/golden"
)

// The rules of the pairs of sharepairs.go that a program reaches only when
// two paths of the control flow give the same pair in different ways.

func shareVar(name string) *types.Var {
	return types.NewVar(token.NoPos, nil, name, types.NewSlice(types.Typ[types.Int]))
}

// TestSharePairAdd: a pair that comes two times keeps the weaker claim of
// each one, in both orders.
func TestSharePairAdd(t *testing.T) {
	x, y := shareVar("x"), shareVar("y")
	strong := sharePair{a: sharePlace{x, nil}, b: sharePlace{y, nil}, exact: true, param: true}
	weak := sharePair{a: sharePlace{x, nil}, b: sharePlace{y, nil}, cell: true, aLong: true, bLong: true}
	for _, order := range [][]sharePair{{strong, weak}, {weak, strong}, {strong, weak.flip()}} {
		ids, s := shareIDs{}, shareState{}
		for _, p := range order {
			s.add(ids, p)
		}
		got := s.sorted()
		if len(got) != 1 {
			t.Fatalf("%d pairs, want 1", len(got))
		}
		if p := got[0]; p.exact || p.param || !p.cell || !p.aLong || !p.bLong {
			t.Errorf("the pair is %+v, want the weaker claim of both", p)
		}
		if s.add(ids, strong) {
			t.Error("a stronger claim changes the state")
		}
	}
}

// TestSharePairCut: a place that is cut is not exact.
func TestSharePairCut(t *testing.T) {
	x, y := shareVar("x"), shareVar("y")
	long := []string{".a", "*", ".a", "*", ".a", "*", ".a"}
	for _, p := range []sharePair{
		{a: sharePlace{x, long}, b: sharePlace{y, nil}, exact: true},
		{a: sharePlace{x, nil}, b: sharePlace{y, long}, exact: true},
	} {
		s := shareState{}
		s.add(shareIDs{}, p)
		got := s.sorted()[0]
		if got.exact || len(got.a.path)+len(got.b.path) != maxShareSteps {
			t.Errorf("the pair is %+v", got)
		}
	}
	// A state with too many pairs is cut, and no memory is lost.
	ids, s := shareIDs{}, shareState{}
	for i := 0; i <= maxSharePairs; i++ {
		s.add(ids, sharePair{a: sharePlace{x, []string{"s[]"}}, b: sharePlace{shareVar("v"), []string{".a", "*", ".a"}}, exact: true})
	}
	if got := s.bound(ids); len(got) != maxSharePairs+1 {
		t.Errorf("%d pairs, want one for each variable", len(got))
	}
}

func TestSameStep(t *testing.T) {
	for _, c := range []struct {
		a, b string
		want bool
	}{
		{".a", ".a", true}, {".a", ".b", false}, {"*", "*", true}, {"*", ".a", false},
		{"s[]", "s[0]", true}, {"s[0]", "s[0]", true}, {"s[0]", "s[1]", false},
		{"s[]", "a[]", false}, {"s[]", "k[]", false}, {"k[]", "k[]", true},
		// This pass of a loop, an earlier pass, and another loop.
		{"s[@1]", "s[@1]", true}, {"s[@1]", "s[<1]", false}, {"s[<1]", "s[<1]", true},
		{"s[@1]", "s[@2]", true}, {"s[@1]", "s[<2]", true}, {"s[@1]", "s[0]", true}, {"s[<1]", "s[]", true},
	} {
		if got := sameStep(c.a, c.b); got != c.want {
			t.Errorf("sameStep(%s, %s) = %v", c.a, c.b, got)
		}
		if got := sameStep(c.b, c.a); got != c.want {
			t.Errorf("sameStep(%s, %s) = %v", c.b, c.a, got)
		}
	}
}

// TestShareMeets: the memory of x.a is the memory of y.a for an exact pair
// x, y, and any memory of y for another one.
func TestShareMeets(t *testing.T) {
	x, y := shareVar("x"), shareVar("y")
	for _, exact := range []bool{true, false} {
		for _, flip := range []bool{true, false} {
			p := sharePair{a: sharePlace{x, nil}, b: sharePlace{y, nil}, exact: exact, aLong: true}
			if flip {
				p = p.flip()
			}
			s := shareState{}
			s.add(shareIDs{}, p)
			m := s.meets(sharePlace{x, []string{"*", ".a"}})
			if len(m) != 1 {
				t.Fatalf("%d places, want 1", len(m))
			}
			want := 0
			if exact {
				want = 2
			}
			if m[0].y.v != y || len(m[0].y.path) != want || m[0].pair.cell != exact || m[0].pair.aLong == exact {
				t.Errorf("exact %v: %+v", exact, m[0])
			}
			if len(s.meets(sharePlace{shareVar("z"), nil})) != 0 {
				t.Error("another variable has a pair")
			}
		}
	}
}

// TestSharePairsAcrossPackages translates testdata/sharepairspkg/app, which
// writes memory with two names from a function of package lib. Run with
// -update to write the expected file.
func TestSharePairsAcrossPackages(t *testing.T) {
	dir := filepath.Join("testdata", "sharepairspkg", "app")
	var gen string
	res, err := Dir(dir, Options{})
	if err == nil {
		gen = res.Gen
	}
	golden.Check(t, dir, gen, err)
}
