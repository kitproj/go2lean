// Package loopdivide has loops that divide a signed number until it is 0: go2lean supplies
// the absolute value of the number as the measure.
package loopdivide

//lean:ensures true
func Digits(n int64) int {
	d := 0
	for n != 0 {
		n /= 10
		d++
	}
	return d
}

// Post has the step in the post statement, and a condition with two parts.
//
//lean:ensures true
func Post(v int, max byte) byte {
	var c byte
	for n := v; c < max && n != 0; n = n / 2 {
		c++
	}
	return c
}

type Small int8

//lean:ensures result == 0
func Named(n Small) Small {
	for n != 0 {
		n /= 3
	}
	return n
}

// Sum has the step between other statements.
//
//lean:ensures true
func Sum(n int32) int32 {
	s := int32(0)
	for n != 0 {
		s += n % 10
		n /= 10
		if s > 100 {
			break
		}
	}
	return s
}
