package main

import (
	_ "embed"
	"errors"
	"fmt"
	"io"
	"os"
	"path/filepath"
	"strings"
)

//go:embed assets/CheckAxioms.lean
var checkAxioms string

//go:embed assets/lean-toolchain
var leanToolchain string

const lakefileTemplate = `name = "%[1]s"
defaultTargets = ["%[2]s"]

[leanOptions]
autoImplicit = false
# Std.WP, vcgen and the loop invariant syntax are experimental in Lean 4.36.
experimental.vcgen = true
experimental.intrinsic = true

[[require]]
name = "go2lean"
git = "https://github.com/kitproj/go2lean"
rev = "%[3]s"
subDir = "lean"

[[lean_lib]]
name = "%[2]s"
`

// libraryRev is the git revision of the Go2Lean Lean library that a new
// project uses: the tag of this release (such as v0.1.0), or main for a
// build that is not a release.
func libraryRev() string {
	if strings.HasPrefix(version, "v") {
		return version
	}
	return "main"
}

// initProject makes a Lake project in leanDir for the generated files of
// library root. It does not change a file that is there.
func initProject(leanDir, root string, stdout io.Writer) error {
	files := map[string]string{
		"lean-toolchain":           leanToolchain,
		"lakefile.toml":            fmt.Sprintf(lakefileTemplate, strings.ToLower(root), root, libraryRev()),
		root + ".lean":             "",
		"scripts/CheckAxioms.lean": checkAxioms,
		".gitignore":               ".lake/\n",
	}
	for name, content := range files {
		path := filepath.Join(leanDir, name)
		if _, err := os.Stat(path); err == nil {
			fmt.Fprintf(stdout, "%s: is there, not changed\n", path)
			continue
		} else if !errors.Is(err, os.ErrNotExist) {
			return err
		}
		if err := writeFile(path, content); err != nil {
			return err
		}
		fmt.Fprintf(stdout, "%s: made\n", path)
	}
	fmt.Fprintf(stdout, "Next: go2lean gen -lean %s -root %s <package dir>, then go2lean check.\n", leanDir, root)
	return nil
}
