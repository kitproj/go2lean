package translate

import (
	"go/ast"
	"go/token"
	"path/filepath"
	"slices"
	"strconv"
	"strings"
)

// The packages that the files of the module import, also of another module, and
// that the package that go2lean translates need not import (issue #1365).
//
// A program is a main package and all that it imports. If main is in the module
// of the translated package, moduleFiles has its files, but not those of the
// other modules that it imports, and an init function there can write a variable
// of the standard library too. So the imports of all the files of the module are
// the start, and go list gives the packages from there.

// outsideFiles are the files of these packages that import a package, with
// their syntax. pkgs has the import path of the package of each file.
type outsideFiles struct {
	files []*ast.File
	pkgs  []string
	// unread says which package go2lean cannot read, or is "". Then nothing is
	// known of what it writes.
	unread string
}

// outsideFiles gives them for the module at root, computed once in a session.
func (t *translator) outsideFiles(root string) *outsideFiles {
	sh := t.opts.shared
	if sh != nil && sh.outside[root] != nil {
		return sh.outside[root]
	}
	files, _ := t.moduleFiles(root)
	out := findOutside(root, files, t.opts.settings.GOFLAGS)
	if sh != nil {
		if sh.outside == nil {
			sh.outside = map[string]*outsideFiles{}
		}
		sh.outside[root] = out
	}
	return out
}

func findOutside(root string, files []*ast.File, goflags string) *outsideFiles {
	out := &outsideFiles{}
	var paths []string
	for _, f := range files {
		for _, imp := range f.Imports {
			if p, err := strconv.Unquote(imp.Path.Value); err == nil && p != "C" && !isStdPath(p) && listable(p) {
				paths = append(paths, p)
			}
		}
	}
	slices.Sort(paths)
	paths = slices.Compact(paths)
	if len(paths) == 0 {
		return out
	}
	// The environment is the one of the user: the program can have cgo on, and
	// its files are then others than those that a model has.
	args := []string{"-e", "-deps", "-json=ImportPath,Dir,GoFiles,CgoFiles,IgnoredGoFiles,Standard,Error"}
	modMod := slices.ContainsFunc(splitFlags(goflags), func(f string) bool { return strings.TrimLeft(f, "-") == "mod=mod" })
	if modMod {
		// go list would look for a module for each path and add it to go.mod.
		args = append(args, "-mod=readonly")
	}
	pkgs, err := runGoList(root, nil, append(append(args, "--"), paths...)...)
	if err != nil {
		out.unread = "the packages that the files of the module import, which go2lean cannot read (" + err.Error() + ")"
		return out
	}
	fset := token.NewFileSet()
	for _, p := range pkgs {
		if p.Standard {
			continue
		}
		if p.Dir == "" {
			if out.unread == "" && (modMod || p.Error == nil || !notInBuild(p.Error.Err)) {
				out.unread = "the package " + p.ImportPath + ", which a file of the module imports, directly or not, and which go2lean cannot read"
			}
			continue
		}
		// IgnoredGoFiles are the files that a build constraint leaves out: they
		// count, as those of the module do.
		for _, name := range slices.Concat(p.GoFiles, p.CgoFiles, p.IgnoredGoFiles) {
			if f := parseModuleFile(fset, filepath.Join(p.Dir, name), name); f != nil {
				out.files = append(out.files, f)
				out.pkgs = append(out.pkgs, p.ImportPath)
			}
		}
	}
	return out
}

// listable tells if the go command can have a package with this import path in
// a module: it has only the characters of one, and is not relative. A pattern
// or a version (x@v1) as an argument of go list means something else.
func listable(path string) bool {
	if path == "" || path[0] == '.' || path[0] == '/' || path[0] == '-' {
		return false
	}
	return !strings.ContainsFunc(path, func(r rune) bool {
		return !(r >= 'a' && r <= 'z' || r >= 'A' && r <= 'Z' || r >= '0' && r <= '9' || strings.ContainsRune("-._~/+", r))
	}) && !strings.Contains(path, "...")
}

// notInBuild tells if an error of go list says that no module of the build has
// the package. go build fails with it too, so a file that imports the package
// is in no program (a test input in testdata, or a file for a tool). Each other
// error, such as a module that is not downloaded, is of a package that a program
// can have. With -mod=mod, go build adds the module, so this does not hold.
func notInBuild(msg string) bool {
	return strings.Contains(msg, "no required module provides package") ||
		strings.Contains(msg, "cannot find module providing package") ||
		strings.Contains(msg, "but does not contain package") ||
		strings.Contains(msg, "is not in std")
}
