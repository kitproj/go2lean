// Command go2lean translates Go source code into Lean 4, so that you can prove
// that a Go program is correct.
//
// M0 has only the command skeleton. The translator is issue #2.
package main

import (
	"fmt"
	"io"
	"os"
)

const usage = `go2lean translates Go into Lean 4 for verification.

Usage:
  go2lean gen ./...      translate packages (not implemented: issue #2)
  go2lean check ./...    translate, then check the proofs (not implemented: issue #2)
  go2lean version        print the version
`

var version = "dev"

func main() {
	os.Exit(run(os.Args[1:], os.Stdout, os.Stderr))
}

func run(args []string, stdout, stderr io.Writer) int {
	if len(args) == 0 {
		fmt.Fprint(stderr, usage)
		return 2
	}
	switch args[0] {
	case "version":
		fmt.Fprintln(stdout, version)
		return 0
	case "gen", "check":
		fmt.Fprintf(stderr, "go2lean %s: not implemented (issue #2)\n", args[0])
		return 1
	case "help", "-h", "--help":
		fmt.Fprint(stdout, usage)
		return 0
	default:
		fmt.Fprintf(stderr, "go2lean: unknown command %q\n\n%s", args[0], usage)
		return 2
	}
}
