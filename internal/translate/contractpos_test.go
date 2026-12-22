package translate

import (
	"strings"
	"testing"
)

// An error of a contract is reported at its function, in its file: the node
// of a contract is parsed apart and its position is an offset, not a place in
// a file (issue #764).
func TestContractErrorPosition(t *testing.T) {
	const a = `package p

// A is not related to the contract in b.go.
func A() int { return 1 }
`
	const b = `package p

type K [2]chan int

// F has a contract that the translator rejects.
//
//lean:ensures r == 0 || m[k] == m[k]
func F(m map[string]K, k string) (r int) { return 0 }
`
	_, err := Sources(map[string][]byte{"a.go": []byte(a), "b.go": []byte(b)}, Options{})
	if err == nil {
		t.Fatal("want an error")
	}
	msg := err.Error()
	if !strings.Contains(msg, "b.go:8") {
		t.Errorf("the error does not name F in b.go:\n%s", msg)
	}
	if strings.Contains(msg, "a.go") {
		t.Errorf("the error names a.go:\n%s", msg)
	}
}
