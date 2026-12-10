// Command go2lean translates Go source code into Lean 4, so that you can prove
// that a Go program is correct.
package main

import (
	"bytes"
	"errors"
	"flag"
	"fmt"
	"io"
	"os"
	"os/exec"
	"path/filepath"
	"strings"

	"github.com/kitproj/go2lean/internal/diff"
	"github.com/kitproj/go2lean/internal/explore"
	"github.com/kitproj/go2lean/internal/translate"
)

const usage = `go2lean translates Go into Lean 4 for verification.

Usage:
  go2lean init [flags]           make a Lake project that uses the Go2Lean library
  go2lean gen [flags] dir...     translate the Go package in each dir
  go2lean check [flags] dir...   gen, then build the Lean project and check the proofs
  go2lean needs [flags] dir...   list the library calls with no model and the unsupported constructs
  go2lean run-diff [flags] dir... run the Go code and the Lean model on the same inputs
  go2lean explore [flags] dir...  search the concurrent programs (//lean:system) for a deadlock
  go2lean version                print the version

For a package "abs", gen writes:
  <lean>/<root>/Gen/Abs.lean      the model and the contracts (overwritten each time)
  <lean>/<root>/Proofs/Abs.lean   the proofs (made one time; new functions get a stub)
  <lean>/<root>.lean              imports the proofs

needs looks at the code that check translates (the code that the contracts
reach), and does not stop at the first error. It counts the uses that share
memory by the rule of docs/design/shared-memory.md that would accept them.
Its flags:
  -all    look at all the code of the packages, with or without contracts
  -json   print JSON

Flags:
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
		fmt.Fprintln(stdout, buildVersion())
		return 0
	case "help", "-h", "--help":
		fmt.Fprint(stdout, usage)
		flags(io.Discard).SetOutput(stdout)
		fs := flags(stdout)
		fs.PrintDefaults()
		return 0
	case "init":
		fs := flags(stderr)
		leanDir := fs.String("lean", "lean", "the Lean project directory")
		root := fs.String("root", "Verify", "the Lean library for the generated files")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if err := initProject(*leanDir, *root, stdout); err != nil {
			fmt.Fprintln(stderr, "go2lean init:", err)
			return 1
		}
		return 0
	case "run-diff":
		fs := flags(stderr)
		leanDir := fs.String("lean", "", leanHelp+", with Go2Lean built")
		cases := fs.Int("cases", 40, "inputs for each function")
		seed := fs.Int64("seed", 1, "the seed of the random inputs")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		defaults(leanDir, nil)
		dirs, err := packageDirs(fs.Args())
		if err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		code := 0
		for _, dir := range dirs {
			rep, err := diff.Run(dir, diff.Options{LeanDir: *leanDir, Cases: *cases, Seed: *seed})
			if err != nil {
				fmt.Fprintf(stderr, "%s: %v\n", dir, err)
				code = 1
				continue
			}
			rep.Print(stdout, dir)
			if len(rep.Mismatches) > 0 {
				code = 1
			}
		}
		return code
	case "explore":
		fs := flags(stderr)
		leanDir := fs.String("lean", "", leanHelp+", with Go2Lean built")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		defaults(leanDir, nil)
		dirs, err := packageDirs(fs.Args())
		if err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		code := 0
		for _, dir := range dirs {
			results, err := explore.Run(dir, *leanDir)
			if err != nil {
				fmt.Fprintf(stderr, "%s: %v\n", dir, err)
				code = 1
				continue
			}
			for _, r := range results {
				fmt.Fprintf(stdout, "%s: %s: %s", dir, r.System, r.Output)
				if !r.OK {
					code = 1
				}
			}
		}
		return code
	case "needs":
		fs := flags(stderr)
		all := fs.Bool("all", false, "look at all the code of the packages, with or without contracts")
		asJSON := fs.Bool("json", false, "print JSON")
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		if fs.NArg() == 0 {
			fmt.Fprintln(stderr, "go2lean needs: no package directories")
			return 2
		}
		dirs, err := listPackageDirs(fs.Args(), *all)
		if err != nil {
			fmt.Fprintf(stderr, "go2lean needs: %v\n", err)
			return 1
		}
		if !needs(dirs, translate.Options{Version: buildVersion(), All: *all}, *asJSON, stdout) {
			return 1
		}
		return 0
	case "gen", "check":
		fs := flags(stderr)
		leanDir := fs.String("lean", "", leanHelp)
		root := fs.String("root", "", rootHelp)
		if err := fs.Parse(args[1:]); err != nil {
			return 2
		}
		defaults(leanDir, root)
		if fs.NArg() == 0 {
			fmt.Fprintf(stderr, "go2lean %s: no package directories\n", args[0])
			return 2
		}
		dirs, err := packageDirs(fs.Args())
		if err != nil {
			fmt.Fprintf(stderr, "go2lean %s: %v\n", args[0], err)
			return 1
		}
		for _, dir := range dirs {
			if err := gen(dir, *leanDir, *root, stdout); err != nil {
				fmt.Fprintln(stderr, err)
				return 1
			}
		}
		if args[0] == "check" {
			if err := check(*leanDir, *root, stdout, stderr); err != nil {
				fmt.Fprintln(stderr, "go2lean check:", err)
				return 1
			}
		}
		return 0
	default:
		fmt.Fprintf(stderr, "go2lean: unknown command %q\n\n%s", args[0], usage)
		return 2
	}
}

const (
	leanHelp = "the Lean project directory (default: the lean directory of this directory or a parent, up to the Go module root)"
	rootHelp = "the Lean library for the generated files (default: the default target of the lakefile.toml, or Verify)"
)

// defaults sets the flags that were not given.
func defaults(leanDir, root *string) {
	if *leanDir == "" {
		*leanDir = findLeanDir()
	}
	if root != nil && *root == "" {
		*root = findRoot(*leanDir)
	}
}

func flags(out io.Writer) *flag.FlagSet {
	fs := flag.NewFlagSet("go2lean", flag.ContinueOnError)
	fs.SetOutput(out)
	return fs
}

func gen(dir, leanDir, root string, stdout io.Writer) error {
	res, err := translate.Dir(dir, translate.Options{Root: root, Version: buildVersion()})
	if err != nil {
		return err
	}
	genPath := filepath.Join(leanDir, root, "Gen", res.Module+".lean")
	proofPath := filepath.Join(leanDir, root, "Proofs", res.Module+".lean")
	if err := writeFile(genPath, res.Gen); err != nil {
		return err
	}
	old, err := os.ReadFile(proofPath)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if proofs := translate.ProofFile(res, root, string(old)); proofs != string(old) {
		if err := writeFile(proofPath, proofs); err != nil {
			return err
		}
	}
	// The library root imports the proofs, so that lake build checks them.
	// The translations of standard library packages in Go2Lean (std/) are
	// not in Go2Lean.lean: a program imports one only when it calls it.
	if root == translate.LibRoot {
		fmt.Fprintf(stdout, "%s → %s\n", dir, genPath)
		return nil
	}
	rootPath := filepath.Join(leanDir, root+".lean")
	imp := "import " + root + ".Proofs." + res.Module + "\n"
	rootSrc, err := os.ReadFile(rootPath)
	if err != nil && !errors.Is(err, os.ErrNotExist) {
		return err
	}
	if !strings.Contains(string(rootSrc), imp) {
		if err := writeFile(rootPath, string(rootSrc)+imp); err != nil {
			return err
		}
	}
	fmt.Fprintf(stdout, "%s → %s\n", dir, genPath)
	return nil
}

func writeFile(path, content string) error {
	if err := os.MkdirAll(filepath.Dir(path), 0o755); err != nil {
		return err
	}
	return os.WriteFile(path, []byte(content), 0o644)
}

// check builds the Lean project, and then runs the axiom check, which fails
// on sorry and on axioms other than the standard three.
func check(leanDir, root string, stdout, stderr io.Writer) error {
	steps := [][]string{{"lake", "build"}}
	if _, err := os.Stat(filepath.Join(leanDir, "scripts", "CheckAxioms.lean")); err == nil {
		steps = append(steps, []string{"lake", "env", "lean", "--run", "scripts/CheckAxioms.lean", root})
	}
	for _, s := range steps {
		var buf bytes.Buffer
		cmd := exec.Command(s[0], s[1:]...)
		cmd.Dir = leanDir
		cmd.Stdout = io.MultiWriter(stdout, &buf)
		cmd.Stderr = io.MultiWriter(stderr, &buf)
		if err := cmd.Run(); err != nil {
			if pos := goPositions(leanDir, buf.String()); len(pos) > 0 {
				fmt.Fprintln(stderr, "\nThe Go functions with errors:")
				for _, p := range pos {
					fmt.Fprintln(stderr, p)
				}
			}
			return fmt.Errorf("%s: %w", strings.Join(s, " "), err)
		}
	}
	return nil
}
