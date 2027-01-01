// Package longarray has array and slice literals with many elements that have no value (issue
// #338). The contract of each function Bad… is false.
package longarray

var big = [2 * 1024 * 1024]byte{42}

var zero [2 * 1024 * 1024]byte

var mid = [9000]int{0: 1, 5000: 7, 8, 8999: 9}

var list = []int{3, 4000: 5}

var rows = [2000][3]int{1: {4, 5}}

// short has each element in the model.
var short = [5]int{1: 2}

//lean:ensures result == 2097152
func Len() int { return len(big) }

// Ends has no index out of range.
//
//lean:ensures true
func Ends() int {
	return int(big[0]) + int(big[len(big)-1]) + int(zero[len(zero)-1]) + short[4]
}

// List reads a slice: a proof does not know the length of a variable.
//
//lean:ensures true
func List() int {
	if len(list) < 4001 {
		return 0
	}
	return list[4000] + list[1] + len(list)
}

// Rows adds two of the arrays in an array.
//
//lean:ensures true
func Rows() int {
	n := 0
	for _, x := range rows[1] {
		n += x
	}
	for _, x := range rows[1999] {
		n += x
	}
	return n
}

//lean:requires 0 <= i && i < 9000
//lean:ensures true
func Mid(i int) int { return mid[i] }

//lean:ensures result == 6
func Local() int {
	a := [5000]int{2: 6}
	return a[2] + a[4999]
}

//lean:ensures result == 2097151
func BadLen() int { return len(big) }

//lean:requires 0 <= i && i <= 9000
//lean:ensures true
func BadMid(i int) int { return mid[i] }

//lean:ensures result == 6
func BadLocal() int {
	a := [5000]int{2: 6}
	return a[1] + a[4999]
}
