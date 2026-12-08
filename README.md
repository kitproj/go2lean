# go2lean

`go2lean` translates Go source code into Lean 4, so that you can prove that a Go program is correct.

You write specifications as `//lean:` comments in the Go file. The file stays valid Go. Lean checks the proofs.

Status: M7, issues #12 and #22, release v0.3.0. The translator handles integers, booleans, structs, slices, arrays, `if`, `switch`, `for` and `range` loops, functions, methods, pointers with one owner (linked lists, trees), and `defer`; maps, strings (read only), `error` values, generics, interfaces of the package, calls to other packages of the program, `sort.Ints`, trusted contracts, and concurrent programs with channels, `WaitGroup` and `Mutex` (deadlock freedom and termination, proved for all interleavings, and `leads_to` for locks). `examples/utf8` is a copy of the standard library package `unicode/utf8`, with its code unchanged: go2lean proves that no function panics and that the results are in range. See [PLAN.md](PLAN.md) and the issues.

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
go run ./cmd/go2lean check -root Examples examples/numbers
```

`go2lean` writes the Lean model to `lean/Examples/Gen/Numbers.lean`, and a proof stub for each function to `lean/Examples/Proofs/Numbers.lean`. Then it builds the Lean project. For `Isqrt` the stub proves the contract with no change: the result is correct, nothing overflows (`r+1` and `n/(r+1)`), there is no division by zero, and the loop terminates.

## Install

Add go2lean as a tool of your Go module, so that `go.mod` records its version:

```sh
go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest
go tool go2lean init
go tool go2lean check ./...
```

Or get a binary for Linux or macOS (amd64 or arm64) from the [releases](https://github.com/kitproj/go2lean/releases). Then follow [the tutorial](docs/tutorial.md). `//go:generate go tool go2lean gen .` in a package is optional.

## Commands

```sh
go2lean init                                 # make a Lake project in lean/ that uses the Go2Lean library
go2lean gen ./mypkg                          # translate; make a proof stub for each new function
go2lean check ./...                          # gen each package with contracts, then build and check the proofs
go2lean run-diff ./mypkg                     # run the Go code and the Lean model on the same inputs
go2lean explore ./mypkg                      # search the concurrent programs for a deadlock or a panic
```

When a proof fails, `check` names the Go function and its position, for example `numbers.go:44: Isqrt: the proof of its contract failed`.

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
| `//lean:invariant e` | directly before a `for` | `e` is true before each iteration and after the loop. |
| `//lean:decreases e` | directly before a `for` | Required on each loop. `e` is an integer that is not negative and gets smaller in each iteration. |
| `//lean:system`, `//lean:terminates` | doc comment of a function | A concurrent program: proofs of no deadlock, of termination, and that each `Lock` is granted. |

A contract is a Go expression, with these differences:

- Integer arithmetic has no overflow: it is on mathematical integers.
- `==` between two conditions means "if and only if".
- `forall i, j int :: e` and `exists i int :: e` quantify over integers. A quantifier extends to the end of its parentheses.
- `a ==> b` means "a implies b". It has the lowest precedence.
- `old(x)` is the value of the parameter `x` at the call. In `//lean:ensures`, a slice parameter that the function writes is its final value.
- `len(a)`, `a[i]` and `perm(a, b)` (the same elements, in any order) are permitted on slices.
- A contract cannot call a function.

In a `range` loop, `//lean:decreases` is not necessary, and in `//lean:invariant` the index variable is the number of iterations that are done.

A slice is a value in the model. A function that writes the elements of a slice parameter returns its final value, and the caller takes it back; this is the same as Go when no other slice shares the memory. The translator rejects the code where memory can be shared: a copy of a slice variable, a slice expression `a[i:j]`, `append` other than `a = append(a, …)` on a local slice, a return of a slice parameter, and the same slice two times in one call.

Each function also gets the obligation that it does not panic (division by zero, and later index out of range and nil).

The proof file belongs to you. `go2lean gen` adds a stub for a new function, and does not change a proof that is there. If the default proof fails, the error shows the condition that it could not prove.

## Layout

| Path | What it is |
|---|---|
| `cmd/go2lean` | The command: `init`, `gen`, `check`, `run-diff` and `explore` |
| `internal/translate` | The translator, and its golden tests in `testdata/` |
| `internal/diff` | The differential test (`run-diff`) |
| `internal/golden` | The golden test harness for the translator |
| `examples/` | Go examples with `//lean:` contracts |
| `lean/Go2Lean/` | The Lean library: the `GoM` monad, Go integers and operations, slices, pointers, the `go_verify` tactic, and the concurrency model (`Conc.lean`) |
| `lean/Examples/Gen/` | Lean models of the examples, made by the translator |
| `lean/Examples/Proofs/` | Proofs of the contracts |
| `lean/scripts/CheckAxioms.lean` | Fails if a proof uses `sorry` or an axiom other than the standard three, or if a contract has no proof |

## Build and check

You need Go and [elan](https://github.com/leanprover/elan) (`brew install elan-init`). The Lean version is in `lean/lean-toolchain`.

```sh
make test
```

This runs `gofmt`, `go vet`, `go test`, `lake build` and the axiom check. CI runs the same checks. A Go test checks that the models in `lean/Examples/Gen/` are up to date with the Go examples.

`lake build` alone passes if a proof has `sorry`. The axiom check finds it.

## Licence

MIT. See [LICENSE](LICENSE).
