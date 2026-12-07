package main

import (
	"bytes"
	"testing"
)

func TestRun(t *testing.T) {
	for _, tc := range []struct {
		args []string
		code int
	}{
		{nil, 2},
		{[]string{"version"}, 0},
		{[]string{"help"}, 0},
		{[]string{"gen"}, 2},
		{[]string{"check", "-lean", "x", "does-not-exist"}, 1},
		{[]string{"nope"}, 2},
	} {
		var out, errOut bytes.Buffer
		if got := run(tc.args, &out, &errOut); got != tc.code {
			t.Errorf("run(%q) = %d, want %d (stderr %q)", tc.args, got, tc.code, errOut.String())
		}
	}
}
