package lib

// Last does not end if n > 0 is odd: a //lean:may_panic function of another
// package that reaches it could prove any contract (issue #797).
//
//lean:decreases n
func Last(n int) int {
	if n == 0 {
		return 0
	}
	return Last(n - 2)
}

// Wrap reaches Last.
func Wrap(n int) int { return Last(n) }

// Plain does not.
func Plain(n int) int { return n }
