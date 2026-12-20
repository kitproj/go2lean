// Package needsstatus uses library models of each fidelity: a havoc
// (time.Now, os.Getwd), an assumption (a buffer), and a call that the
// registry has a helper for and the translator does not dispatch to yet
// (bufio.NewScanner).
package needsstatus

import (
	"bufio"
	"bytes"
	"os"
	"time"
)

// Stamp reads the clock.
func Stamp() int64 {
	return time.Now().Unix()
}

// Where reads the working directory.
func Where() int {
	d, _ := os.Getwd()
	return len(d)
}

// Fill writes a buffer.
func Fill() int {
	var b bytes.Buffer
	b.WriteString("ab")
	return b.Len()
}

// Lines wants a scanner, which has a library helper and no dispatch yet.
func Lines() bool {
	s := bufio.NewScanner(os.Stdin)
	return s.Scan()
}
