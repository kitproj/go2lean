// Package loopmeasure has counting loops with no //lean:decreases line: go2lean supplies the
// measure (issue #1829).
package loopmeasure

type buf struct {
	b []int
	n int
}

//lean:requires true
//lean:ensures len(x) == old(len(x))
func Up(x []int) {
	//lean:invariant 0 <= i && len(x) == old(len(x))
	for i := 0; i < len(x); i++ {
		x[i] = 0
	}
}

//lean:ensures result == 0
func UpTo(n int) int {
	//lean:invariant 0 <= i
	for i := 0; i <= 10; i++ {
		_ = i
	}
	return 0
}

//lean:ensures true
func Down(x []int) int {
	s := 0
	//lean:invariant i < len(x)
	for i := len(x) - 1; i >= 0; i-- {
		s ^= x[i]
	}
	return s
}

//lean:requires n >= 0
//lean:ensures true
func DownTo(n int) {
	for i := n; i > 0; i-- {
	}
}

//lean:ensures true
func Field(b buf) int {
	s := 0
	//lean:invariant 0 <= i
	for i := 0; i < len(b.b); i++ {
		s ^= b.b[i]
	}
	return s
}

//lean:requires b != nil
//lean:ensures true
func Pointer(b *buf) int {
	s := 0
	for i := 0; i < b.n; i++ {
		s ^= i
	}
	return s
}

// The init is before the loop, and there is a break and a continue.
//
//lean:ensures true
func Before(x []int, k int) int {
	i := 0
	//lean:invariant 0 <= i
	for ; i < len(x); i++ {
		if x[i] == k {
			break
		}
		if x[i] < 0 {
			continue
		}
	}
	return i
}

// The line of the user goes first.
//
//lean:ensures true
func Own(n int) {
	//lean:decreases n - i + 5
	for i := 0; i < n; i++ {
	}
}

// A loop of a may_block function need not end, so it has no measure.
//
//lean:may_block
//lean:ensures true
func Blocks(n int) {
	for i := 0; i < n; i++ {
	}
}
