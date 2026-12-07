package translate

import (
	"bytes"
	"encoding/json"
	"fmt"
	"go/importer"
	"go/token"
	"go/types"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"sync"
)

var warnOnce sync.Once

// newImporter returns an importer for the dependencies of the package in dir.
//
// It reads the compiler export data that `go list -export` gives, so the Go
// build cache is reused and no dependency is type-checked from source. If dir
// is empty and no exports are known, or go list fails, it falls back to the
// source importer.
func newImporter(fset *token.FileSet, opts *Options) types.Importer {
	if opts.exports == nil && opts.Dir != "" {
		exports, err := listExports(opts.Dir)
		if err != nil {
			// Say so: type-checking the dependencies from source can take
			// minutes, and it would look like a hang.
			warnOnce.Do(func() {
				fmt.Fprintf(os.Stderr, "go2lean: warning: %v\ngo2lean: type-checking dependencies from source, which is slow\n", err)
			})
		} else {
			opts.exports = exports
		}
	}
	if exports := opts.exports; exports != nil {
		lookup := func(path string) (io.ReadCloser, error) {
			f, ok := exports[path]
			if !ok || f == "" {
				return nil, fmt.Errorf("no export data for %q", path)
			}
			return os.Open(f)
		}
		return importer.ForCompiler(fset, "gc", lookup)
	}
	return importer.ForCompiler(fset, "source", nil)
}

// listExports maps the import path of each dependency of the package in dir
// to its export data file.
func listExports(dir string) (map[string]string, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	cmd := exec.Command("go", "list", "-export", "-deps", "-json=ImportPath,Export", ".")
	cmd.Dir = abs
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go list: %v: %s", err, stderr.String())
	}
	exports := map[string]string{}
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var p struct{ ImportPath, Export string }
		if err := dec.Decode(&p); err != nil {
			return nil, err
		}
		exports[p.ImportPath] = p.Export
	}
	return exports, nil
}
