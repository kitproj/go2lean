# go2lean

`go2lean` translates Go source code into Lean 4, so that you can prove that a Go program is correct.

You write specifications as `//lean:` comments in the Go file. The file stays valid Go. Lean checks the proofs.

Status: M7, issues #12 and #22, release v0.5.0. The translator handles integers, booleans, structs, slices, arrays, `if`, `switch`, `for` and `range` loops, functions, methods, pointers with one owner (linked lists, trees), and `defer`; named types that are not structs (`type ID string`, `type Kind int`, `type IDs []string`) with their methods, `make` with a capacity, `nil` of more types, and `any` with type assertions and type switches on `any` and `error`; maps, strings (with `+`, slice expressions and `[]byte` conversions), `error` values (with `fmt.Errorf`), generics, interfaces of the package, calls to other packages of the program, `sort.Ints`, models of `sort.Strings` and the `slices`, `maps` and `cmp` functions that take no function value, function literals and function values (also in struct fields, and method values), the `sort` and `slices` functions that take a function (also `sort.Sort` of a named slice type), the `strings` functions that take a function of a rune, models of common `strings`, `strconv` and `fmt` functions (`Split`, `Join`, `Contains`, `Replace`, `NewReplacer`, `Fields`, `TrimSpace`, `ToLower`, `ParseUint`, `ParseInt`, `FormatInt`, `Atoi`, `Itoa`, `Sprintf` and others), conversions between strings and runes, the `bytes` functions that mirror them (`Equal`, `Compare`, `TrimSpace`, `Split` and others), `errors.Is`, `errors.As`, `errors.Join`, `errors.Unwrap`, `%w`, error types of the package (also with pointer receivers), and `io.EOF`, `os.ErrNotExist` and `*strconv.NumError`, output, `os.Exit`, `os.Getenv`, files (`os.Open`, `os.ReadFile`), `flag`, `log.Logger`, `sync.Once`, `time.Now` and mutexes (models that do not know the text, the files, the environment or the time), `strings.Builder` and `bytes.Buffer` (with their reads) and `strings.Reader`, `sync/atomic` and `sync.Map` (one goroutine), `net/url` and `regexp` (ports that the differential test checks), `float64` and `float32` (opaque values in proofs, computed as in Go by `run-diff`), `time.Duration` and `time.Time` (dates, `Format`, rounding; in UTC), trusted contracts, and concurrent programs with channels, `WaitGroup` and `Mutex` (deadlock freedom and termination, proved for all interleavings, and `leads_to` for locks). `std/` has copies of the standard library packages `unicode/utf8`, `unicode` and `math/bits`: a call of these packages uses the translation and its proved contract, so no model is trusted; `path` has models with proved specs. `examples/port`, `examples/probe` and `examples/httpget` are copies of code from Kit: go2lean proves what a port string means, and what the ports and schemes of a probe are. See [PLAN.md](PLAN.md) and the issues.

## Example

```go
// Isqrt returns the integer square root of n: the largest r where r*r <= n.
//
//lean:requires n >= 0
//lean:ensures  result >= 0 && result*result <= n && n < (result+1)*(result+1)
func Isqrt(n int) int {
	r := 0
	//lean:invariant 0 <= r && r*r <= n
	//lean:decreases n - r
	for r+1 <= n/(r+1) {
		r++
	}
	return r
}
```

```sh
go tool go2lean check ./...
```

For a package `numbers`, `go2lean` writes the Lean model next to the Go code, to `numbers/numbers_gen.lean`, and a proof stub for each function to `numbers/numbers_proofs.lean`. Then it builds the proofs with the Lake project next to `go.mod` (`go tool go2lean init` makes it) and runs the axiom check. For `Isqrt` the stub proves the contract with no change: the result is correct, nothing overflows (`r+1` and `n/(r+1)`), there is no division by zero, and the loop terminates.

## Install

Add go2lean as a tool of your Go module, so that `go.mod` records its version:

```sh
go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest
go tool go2lean init
go tool go2lean check ./...
```

Or get a binary for Linux or macOS (amd64 or arm64) from the [releases](https://github.com/kitproj/go2lean/releases). Then follow [the tutorial](docs/tutorial.md). `//go:generate go tool go2lean gen .` in a package is optional.

go2lean reads the export data that the go command writes, and a go2lean built with an older Go cannot read the export data of a newer Go. So go2lean stops with an error if the `go` or `toolchain` line of `go.mod` needs a newer minor version of Go (1.25 for a go2lean built with 1.24; a newer patch is fine) than the Go it was built with. `go tool go2lean` builds go2lean with the Go of the module. For a binary, run `go install github.com/kitproj/go2lean/cmd/go2lean@latest` with the newer Go.

## Commands

```sh
go2lean init                                 # make a Lake project next to go.mod that uses the Go2Lean library
go2lean gen ./mypkg                          # translate; make a proof stub for each new function
go2lean check ./...                          # gen each package with contracts, then build and check the proofs
go2lean needs ./...                          # list the library code with no model and the unsupported constructs
go2lean run-diff ./mypkg                     # run the Go code and the Lean model on the same inputs
go2lean explore ./mypkg                      # search the concurrent programs for a deadlock or a panic
go2lean refute ./mypkg.F 0 '"a"' '[]int{1}'  # prove that the contract of F is false for these inputs
```

When a proof fails, `check` names the Go function and its position, for example `numbers.go:44: Isqrt: the proof of its contract failed`.

`refute` takes a function and Go literals for its parameters (the receiver first). It runs the call in Go and in the Lean model, prints both results (a value, or a panic), and proves the Lean theorem `F.refuted : ¬ F.spec` with `decide` (or `native_decide`, which it names), and lists the axioms of the proof. If the call reaches a model whose value the model does not know (an `opaque` value such as `time.ParseDuration`, a trusted function), it says that it cannot decide. If the contract holds for the input, or the input does not meet the requires lines, it says so: the input is not a counterexample. `-keep` writes the theorem to `<dir>/<pkg>_refute.lean`. See "When a contract is false" in [the tutorial](docs/tutorial.md).

`needs` looks at the code that `check` translates (the code that the contracts reach), and does not stop at the first error. It groups the uses by function (or type, or variable), puts the one with the most uses first, and gives the open issue for each one or the links to search for one and open one. The uses of packages of other modules, which go2lean does not translate (issue #78), have a heading of their own. `-all` looks at all the code of the packages, with or without contracts. `-json` prints JSON for a script. If `go list` fails on a package (a missing import, or code that does not compile), `needs` gives the error of `go list` for that package and goes on with the others. For example:

```
Library code with no model: 1, at 2 places

    2  os.Getenv
       no issue: search https://github.com/kitproj/go2lean/issues?q=os.Getenv or open https://github.com/kitproj/go2lean/issues/new?title=Model+for+os.Getenv
       at: shapes/shapes.go:14:5, shapes/shapes.go:22:30

Unsupported constructs: 0, at 0 places
```

## Documents

- [docs/tutorial.md](docs/tutorial.md): verify your first Go functions, step by step.
- [docs/contracts.md](docs/contracts.md): the contract language.
- [docs/subset.md](docs/subset.md): the Go that go2lean translates, and what comes later.
- [docs/trust.md](docs/trust.md): what a proof means, and what you must trust.

## Contracts

| Comment | Where | Meaning |
|---|---|---|
| `//lean:requires e` | doc comment of a function | The caller must make `e` true. |
| `//lean:ensures e` | doc comment of a function | The function makes `e` true when it returns. `result` is the result (`result0`, `result1`, … for more than one; named results by their names). |
| `//lean:invariant e` | directly before a `for` or `range` loop | `e` is true before each iteration and when the loop ends. More than one line means "all of them". |
| `//lean:decreases e` | directly before a `for` loop | Required on each `for` loop; not necessary on a `range` loop. `e` is an integer that is not negative and gets smaller in each iteration. |
| `//lean:trusted` | doc comment of a function | go2lean does not translate the body. The contract is an axiom: the proofs of callers use it, and the axiom check lists it. |
| `//lean:may_panic` | doc comment of a function | The function can panic. The postcondition is true when it returns. |
| `//lean:system` | doc comment of a function | A concurrent program: a proof that no schedule deadlocks or panics. |
| `//lean:terminates` | with `//lean:system` | Also a proof that every execution ends, and that each goroutine that waits at a `Lock` gets it. |

A contract is a Go expression. These are the main differences ([docs/contracts.md](docs/contracts.md) has all of them):

- Integer arithmetic has no overflow: it is on mathematical integers.
- `==` between two conditions means "if and only if".
- `forall i, j int :: e` and `exists i int :: e` quantify over integers. A quantifier extends to the end of its parentheses.
- `a ==> b` means "a implies b". It has the lowest precedence.
- `old(x)` is the value of the parameter `x` at the call. In `//lean:ensures`, a slice parameter that the function writes is its final value.
- `len(a)`, `a[i]` and `perm(a, b)` (the same elements, in any order) are permitted on slices and arrays.
- `has(m, k)` is true if `k` is a key of the map `m`.
- `length(p)` is the number of nodes in a linked list from the pointer `p`.
- In a loop invariant, `entry(x)` is the value of `x` when the loop starts. In a `range` loop, `iterations()` is the number of iterations that are done, and the index variable is also that number.
- A contract cannot call a function.

A slice is a value in the model. A function that writes the elements of a slice parameter returns its final value, and the caller takes it back; this is the same as Go when no other slice shares the memory. The translator rejects the code where memory can be shared: a copy of a slice variable, `append` other than `a = append(a, …)` on a local slice, a return of a slice parameter, and the same slice two times in one call. A slice expression `a[i:j]` is permitted only in a function that writes no slice and does not return the slice expression. `string(p)` and `[]byte(s)` are copies. See [docs/subset.md](docs/subset.md).

Each contract also says that the function does not panic, unless the function has `//lean:may_panic`. The proof covers each panic of the model: division by zero, an index or a slice bound out of range, a nil pointer dereference, a write to a nil map, a failed type assertion, a negative length in `make`, and a call of `panic`. Each loop must also terminate. Integer overflow wraps, as in Go. It is not a panic, but the proof fails if the wrapped value does not satisfy the contract.

The proof file belongs to you. `go2lean gen` adds a stub for a new function, and does not change a proof that is there. If the default proof fails, the error shows the condition that it could not prove.

## Using go2lean with an agent

These rules are for a coding agent (or a person) that adds contracts and proofs.

Before you start, and after you add contracts, run `go tool go2lean needs ./...`. It lists all the library calls with no model and the unsupported constructs in the code that the contracts reach, at one time. Plan the trusted functions (see below) from this list before you write proofs.

When a proof fails:

1. Read the build output. `check` names the Go function and the line in the proof file. The Lean error above it shows the condition that `go_verify` could not prove: the hypotheses, and the goal under `⊢`.
2. Decide what is wrong. If the condition is false, the contract or the code is wrong: correct the one that does not agree with the intent. If the condition is true but needs a fact about the earlier iterations, add a `//lean:invariant`. If the condition is true and follows from the hypotheses, write the proof by hand.
3. To write a proof by hand, change `go_verify [F]` in the proof file to `vcgen [F]` and `all_goals go_auto`. Then add a `case vcN => …` for each condition that stays. The build output gives the name `vcN`. See steps 3 and 4 of [docs/tutorial.md](docs/tutorial.md).
4. Never use `sorry` to make a failure go away. The axiom check rejects it.

When go2lean cannot translate the code:

1. Read the error. It gives the Go position and the reason, and the steps that follow. For example:

   ```
   port.go:12:9: strings.Replace has no model in go2lean v0.5.0
       Upgrade go2lean: go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest. If it is still missing, add a 👍 to its issue: https://github.com/kitproj/go2lean/issues/41
   ```

   Do the steps: a newer version can have the model. A 👍 on the issue, or a new issue, tells the project which models to add next.
2. Look for the construct in [docs/subset.md](docs/subset.md). It shows what is supported, and the rules for shared memory.
3. Do not change working production code only to make it translate.
4. Put the code that go2lean cannot translate in a small function, and give it `//lean:trusted` and a contract. A trusted contract is an axiom: go2lean does not prove it. The axiom check lists each trusted contract, so a person can review it.

The work is done when all of these are true:

- `go tool go2lean check ./...` exits with status 0.
- The axiom check prints `checked N theorems, 0 with sorry or other axioms` and `checked N contracts, 0 without a proof`. If it prints `the proofs trust these contracts (//lean:trusted)`, each item in the list is a contract that a person must accept.
- The generated Lean is up to date. CI can run `go tool go2lean gen ./...` and then `git diff --exit-code`.

`lake build` alone is not sufficient: it passes when a proof has `sorry`.

## Layout

| Path | What it is |
|---|---|
| `cmd/go2lean` | The command: `init`, `gen`, `check`, `needs`, `run-diff`, `explore` and `refute` |
| `internal/translate` | The translator, and its golden tests in `testdata/` |
| `internal/diff` | The differential test (`run-diff`), and `refute` |
| `internal/golden` | The golden test harness for the translator |
| `examples/` | Go examples with `//lean:` contracts |
| `lean/Go2Lean/` | The Lean library: the `GoM` monad, Go integers and operations, slices, pointers, the `go_verify` tactic, and the concurrency model (`Conc.lean`) |
| `examples/<dir>/<pkg>_gen.lean` | The Lean model of each example, made by the translator |
| `examples/<dir>/<pkg>_proofs.lean` | The proofs of its contracts |
| `lakefile.toml`, `lean-toolchain` | The Lake project of this Go module, which builds the Lean files of the examples. It requires the library in `lean/` |
| `lean/scripts/CheckAxioms.lean` | Fails if a proof uses `sorry` or an axiom other than the standard three, or if a contract has no proof |

## Build and check

You need Go and [elan](https://github.com/leanprover/elan) (`brew install elan-init`). The Lean version is in `lean/lean-toolchain`.

```sh
make test
```

This runs `gofmt`, `go vet`, `go test`, `lake build` (of the library in `lean/`, and of the examples at the root) and the axiom check. CI runs the same checks. A Go test checks that the models `examples/*/*_gen.lean` are up to date with the Go examples.

`lake build` alone passes if a proof has `sorry`. The axiom check finds it.

To check one example of this repository:

```sh
go run ./cmd/go2lean check ./examples/numbers
```

To translate a copy of a standard library package in `std/` into the library: `go run ./cmd/go2lean gen -lib ./std/utf8`.

## Licence

MIT. See [LICENSE](LICENSE).
