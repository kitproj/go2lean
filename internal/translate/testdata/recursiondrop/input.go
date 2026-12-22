package recursiondrop

// The contract of Kept does not reach the others: the functions of a cycle
// that does not translate are left out together, also those that translate.
//
//lean:ensures result == 1
func Kept() int { return 1 }

func even(n int) bool { return n == 0 || odd(n-1) }

func odd(n int) bool { return n != 0 && even(n-1) }

func user() bool { return even(4) }

func userOdd() bool { return odd(3) }
