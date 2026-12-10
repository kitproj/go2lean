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

// loadPackages runs go list on the package in opts.Dir: it sets the export
// data files and the modules of the dependencies, and the import path and
// the module of the package if they are not set.
func loadPackages(opts *Options) {
	pkgs, err := listPackages(opts.Dir)
	if err != nil {
		// Say so: type-checking the dependencies from source can take
		// minutes, and it would look like a hang.
		warnOnce.Do(func() {
			fmt.Fprintf(os.Stderr, "go2lean: warning: %v\ngo2lean: type-checking dependencies from source, which is slow\n", err)
		})
		return
	}
	opts.exports = map[string]string{}
	opts.modules = map[string]string{}
	for _, p := range pkgs {
		opts.exports[p.ImportPath] = p.Export
		if p.Module != nil {
			opts.modules[p.ImportPath] = p.Module.Path
		}
		if !p.DepOnly && opts.PkgPath == "" {
			opts.PkgPath = p.ImportPath
			if p.Module != nil {
				opts.ModulePath = p.Module.Path
			}
		}
	}
}

// newImporter returns an importer for the dependencies of the package.
//
// It reads the compiler export data that `go list -export` gives (see
// loadPackages), so the Go build cache is reused and no dependency is
// type-checked from source. If no exports are known, it falls back to the
// source importer.
func newImporter(fset *token.FileSet, opts *Options) types.Importer {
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

// listedPackage is the output of go list for one package.
type listedPackage struct {
	ImportPath, Export string
	DepOnly            bool
	Module             *struct{ Path string }
}

// listPackages lists the package in dir and its dependencies, with their
// export data files and modules.
func listPackages(dir string) ([]listedPackage, error) {
	abs, err := filepath.Abs(dir)
	if err != nil {
		return nil, err
	}
	cmd := exec.Command("go", "list", "-export", "-deps", "-json=ImportPath,Export,DepOnly,Module", ".")
	cmd.Dir = abs
	var stderr bytes.Buffer
	cmd.Stderr = &stderr
	out, err := cmd.Output()
	if err != nil {
		return nil, fmt.Errorf("go list: %v: %s", err, stderr.String())
	}
	var pkgs []listedPackage
	dec := json.NewDecoder(bytes.NewReader(out))
	for dec.More() {
		var p listedPackage
		if err := dec.Decode(&p); err != nil {
			return nil, err
		}
		pkgs = append(pkgs, p)
	}
	return pkgs, nil
}
