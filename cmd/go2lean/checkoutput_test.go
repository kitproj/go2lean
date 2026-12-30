package main

import (
	"bytes"
	"os"
	"path/filepath"
	"runtime"
	"strings"
	"testing"
)

// The caller of check can give one writer for the output and for the errors,
// as most tests here do. check loses no line when lake writes to both at one
// time (issue #1501). The lake of this test is a shell script.
// It writes less than 32 KB to each stream, the size of one read of os/exec, so that no
// line comes in two parts.
func TestCheckOneWriter(t *testing.T) {
	if runtime.GOOS == "windows" {
		t.Skip("the lake of this test is a shell script")
	}
	bin := t.TempDir()
	script := `#!/bin/sh
(i=0; while [ $i -lt 2000 ]; do echo "out $i"; i=$((i+1)); done) &
(i=0; while [ $i -lt 2000 ]; do echo "err $i" >&2; i=$((i+1)); done) &
wait
`
	if err := os.WriteFile(filepath.Join(bin, "lake"), []byte(script), 0o755); err != nil {
		t.Fatal(err)
	}
	t.Setenv("PATH", bin+string(os.PathListSeparator)+os.Getenv("PATH"))
	p := &project{dir: t.TempDir()}
	var out bytes.Buffer
	if err := p.check(nil, &out, &out); err != nil {
		t.Fatal(err)
	}
	// check runs lake two times: the build, and the axiom check.
	got := map[string]int{}
	for _, l := range strings.Split(strings.TrimSuffix(out.String(), "\n"), "\n") {
		got[l[:min(len(l), 4)]]++
	}
	if len(got) != 2 || got["out "] != 4000 || got["err "] != 4000 {
		t.Errorf("the lines of the output by their start = %q, want 4000 of each of \"out \" and \"err \"", got)
	}
}
