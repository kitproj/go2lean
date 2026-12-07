# go2lean

`go2lean` translates Go source code into Lean 4, so that you can prove that a Go program is correct.

You write specifications as `//lean:` comments in the Go file. The file stays valid Go. Lean checks the proofs.

Status: M1. The translator handles integers, booleans, structs, `if`, `switch`, `for` loops and calls between functions. Slices, maps and strings come next (#3). See [PLAN.md](PLAN.md) and the issues.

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

## Contracts

| Comment | Where | Meaning |
|---|---|---|
| `//lean:requires e` | doc comment of a function | The caller must make `e` true. |
| `//lean:ensures e` | doc comment of a function | The function makes `e` true when it returns. `result` is the result (`result0`, `result1`, … for more than one; named results by their names). |
| `//lean:invariant e` | directly before a `for` | `e` is true before each iteration and after the loop. |
| `//lean:decreases e` | directly before a `for` | Required on each loop. `e` is an integer that is not negative and gets smaller in each iteration. |

A contract is a Go expression, with two differences: integer arithmetic has no overflow (it is on mathematical integers), and `==` between two conditions means "if and only if". A contract cannot call a function.

Each function also gets the obligation that it does not panic (division by zero, and later index out of range and nil).

The proof file belongs to you. `go2lean gen` adds a stub for a new function, and does not change a proof that is there. If the default proof fails, the error shows the condition that it could not prove.

## Layout

| Path | What it is |
|---|---|
| `cmd/go2lean` | The command: `gen` and `check` |
| `internal/translate` | The translator, and its golden tests in `testdata/` |
| `internal/golden` | The golden test harness for the translator |
| `examples/` | Go examples with `//lean:` contracts |
| `lean/Go2Lean/` | The Lean library: the `GoM` monad, Go integers and operations, slices, the `go_verify` tactic |
| `lean/Examples/Gen/` | Lean models of the examples, made by the translator (`BinSearch` is still by hand, until #3) |
| `lean/Examples/Proofs/` | Proofs of the contracts |
| `lean/scripts/CheckAxioms.lean` | Fails if a proof uses `sorry` or an axiom other than the standard three, or if a contract has no proof |

## Build and check

You need Go and [elan](https://github.com/leanprover/elan) (`brew install elan-init`). The Lean version is in `lean/lean-toolchain`.

```sh
make test
```

This runs `gofmt`, `go vet`, `go test`, `lake build` and the axiom check. CI runs the same checks. A Go test checks that the models in `lean/Examples/Gen/` are up to date with the Go examples.

`lake build` alone passes if a proof has `sorry`. The axiom check finds it.
