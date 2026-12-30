package translate

import (
	"strings"
	"testing"
)

// TestHeapDecode has a method of the type of a field of a //lean:heap node, which the
// library runs in a trusted function, and tells if the field can have memory of other code
// after the call (issue #1165).
func TestHeapDecode(t *testing.T) {
	const decode, text = "func (x *BS) UnmarshalJSON(b []byte) error", "func (x *BS) UnmarshalText(b []byte) error"
	for _, tc := range []struct {
		method string
		bad    bool
	}{
		{decode + " { *x = b; return nil }", true},
		{text + " { *x = b; return nil }", true},
		{decode + " { *x = b[1:]; return nil }", true},
		{decode + " { c := b; *x = BS(c); return nil }", true},
		{decode + " { y := x; *y = b; return nil }", true},
		{decode + " { set(x, b); return nil }\n\nfunc set(x *BS, b []byte) { *x = b }", true},
		{decode + " { *x = shared; return nil }", true},
		{decode + " { *x = get(); return nil }\n\nfunc get() BS { return shared }", true},
		{decode + " { shared = *x; return nil }", true},
		{decode + " { f := func() { *x = b }; f(); return nil }", true},
		{decode + " { *x = bytes.TrimSpace(b); return nil }", true},
		{"func (x *BS) Scan(s any) error { *x = s.([]byte); return nil }", true},

		{decode + " { *x = slices.Clone(b); return nil }", false},
		{decode + " { *x = append((*x)[:0], b...); return nil }", false},
		{decode + " { *x = append(BS(nil), b...); return nil }", false},
		{decode + " { *x = make(BS, len(b)); copy(*x, b); return nil }", false},
		{decode + " { *x = nil; return errors.New(\"a\") }", false},
		{text + " { *x = BS(string(b)); return nil }", false},
	} {
		t.Run(tc.method, func(t *testing.T) {
			t.Parallel()
			src := `package p

import (
	"bytes"
	"encoding/json"
	"errors"
	"fmt"
	"slices"
)

var (
	_ = bytes.Equal
	_ = errors.New
	_ = slices.Clone[[]byte]
)

type BS []byte

` + tc.method + `

//lean:heap
type P struct {
	N int
	B BS
}

//lean:trusted
//lean:requires p != nil
//lean:ensures true
func T(p *P, d []byte) { json.Unmarshal(d, p); fmt.Sscan(string(d), p) }
`
			if strings.Contains(tc.method, "shared") {
				src += "\nvar shared BS\n"
			}
			_, err := Sources(map[string][]byte{"p.go": []byte(src)}, Options{})
			if tc.bad && (err == nil || !strings.Contains(err.Error(), "a second name")) || !tc.bad && err != nil {
				t.Errorf("error = %v, want an error: %v", err, tc.bad)
			}
		})
	}
}
