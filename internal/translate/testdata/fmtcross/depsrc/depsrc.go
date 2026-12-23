// Package depsrc gives errors to package srcvalue.
package depsrc

import (
	"fmt"
	"os"
	"strings"
)

// src_reg

var lastSrcReg error

func RegisterSrcReg(e error) { lastSrcReg = e }
func LastSrcReg() error      { return lastSrcReg }

// src_depwrap

func WrapSrcDepwrap(e error) error { return e }

// src_depwrap2

func WrapSrcDepwrap2(e error) error { return e }

// src_deplocalvar

var NSrcDeplocalvar int

type badSrcDeplocalvar struct{}

func (badSrcDeplocalvar) Error() string { NSrcDeplocalvar++; return "x" }

func FSrcDeplocalvar() error { var e error = badSrcDeplocalvar{}; return e }

// src_depgen

func FSrcDepgen[T error](e T) error { return e }

// src_depiface

type GSrcDepiface interface{ Get() error }

func FSrcDepiface(g GSrcDepiface) error { return g.Get() }

// src_depcb

func FSrcDepcb(g func() error) error { return g() }

// src_depfield

type SSrcDepfield struct{ E error }

func (s SSrcDepfield) Get() error { return s.E }

// src_depouter

type OSrcDepouter struct{ E error }

func (o OSrcDepouter) Error() string { return "o" + o.E.Error() }

func FSrcDepouter(e error) error { return OSrcDepouter{e} }

// ok_dep

func FOkDep(n int) error {
	if n > 0 {
		return fmt.Errorf("n is %d", n)
	}
	return nil
}

// ok_depwrap

func FOkDepwrap() error {
	if _, err := os.Stat("/nope"); err != nil {
		return fmt.Errorf("n: %w", err)
	}
	return nil
}

// ok_p_msg

type EOkPMsg struct {
	S []string
	M string
}

func (e *EOkPMsg) Error() string { return e.M + strings.Join(e.S, ",") }

// ok_nested

type AOkNested struct{ X int }

func (a AOkNested) String() string { return "a" }

type BOkNested struct{ X int }

type TOkNested struct {
	AOkNested AOkNested
	BOkNested BOkNested
	L         []AOkNested
}

func (t TOkNested) String() string { return fmt.Sprintf("%v %v %v", t.A, t.B, t.L) }

// ok_dep_table

type COkDepTable int

const Red COkDepTable = 0

var namesOkDepTable = map[COkDepTable]string{Red: "red"}

func (c COkDepTable) String() string { return namesOkDepTable[c] }
