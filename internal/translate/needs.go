package translate

import (
	"fmt"
	"sort"
)

// Needs translates the Go package in dir, as Dir does, and gives all the
// translation errors, in the order of their positions. Each error of kind
// NoModel is a library call that has no model, and each error of kind
// Unsupported is a construct that the translator does not support. It is
// for go2lean needs.
//
// The error is not nil only if the package cannot be read, parsed or
// type-checked, or if the translator fails.
func Needs(dir string, opts Options) (errs []*Error, err error) {
	srcs, err := readDir(dir)
	if err != nil {
		return nil, err
	}
	opts.Dir = dir
	t, err := check(srcs, opts)
	if err != nil {
		return nil, err
	}
	defer func() {
		if r := recover(); r != nil {
			errs, err = nil, fmt.Errorf("go2lean failed on this package: %v", r)
		}
	}()
	t.run()
	// A declaration can be translated more than one time (for example, the
	// instances of a generic function), so the same error can come again.
	seen := map[string]bool{}
	for _, e := range t.errs {
		if k := e.Error(); !seen[k] {
			seen[k] = true
			errs = append(errs, e)
		}
	}
	sort.SliceStable(errs, func(i, j int) bool {
		a, b := errs[i].Pos, errs[j].Pos
		if a.Filename != b.Filename {
			return a.Filename < b.Filename
		}
		return a.Offset < b.Offset
	})
	return errs, nil
}
