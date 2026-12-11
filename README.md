# go2lean

`go2lean` translates Go into Lean 4, so you can **prove** that your Go code is correct, instead of only testing it.

You write the specification as `//lean:` comments; the file stays ordinary Go. `go2lean` turns each function into a Lean model, and Lean checks a proof of its contract for every input.

## Why use it

Tests check the inputs you thought of. A proof covers all of them. Use go2lean for the small pieces of code where a bug is costly and the inputs are hard to enumerate: parsers, validators, authorization checks, schedulers, concurrency.

- **No panics, no infinite loops.** Unless a function is marked `//lean:may_panic`, its proof also shows that it never divides by zero, indexes out of range, dereferences nil or fails a type assertion. It also shows that every loop terminates.
- **Concurrency.** For `//lean:system` programs, go2lean proves deadlock freedom (and optionally termination) over *every* interleaving of goroutines, channels, `WaitGroup`s and mutexes.
- **Counterexamples.** When a contract is false, `go2lean refute` takes the input that breaks it, runs it in Go and in Lean, and proves that the contract fails. That gives you a reproducible bug, not a vague proof failure.
- **Honest about trust.** An axiom check lists every assumption a proof rests on: each `//lean:trusted` function and each library model. `sorry` is rejected.
- **Your code stays Go.** You don't need to rewrite anything in a proof language, and contracts are Go expressions. go2lean has found real bugs in [Kit](https://github.com/kitproj/kit) this way.

## Example

```go
// Isqrt returns the integer square root of n.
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

This proves that the result is correct and that nothing overflows. It also proves that there is no division by zero and that the loop terminates. You don't write a proof by hand.

## Install

```sh
go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest
go tool go2lean init        # make a Lake project next to go.mod
go tool go2lean check ./...
```

You need [elan](https://github.com/leanprover/elan) for Lean. Binaries for Linux and macOS are on the [releases](https://github.com/kitproj/go2lean/releases) page. A go2lean binary can't read code for a newer minor version of Go than the one it was built with. `go tool go2lean` always uses your module's Go, so it avoids this.

## Commands

```sh
go2lean check ./...                          # translate, then build and check the proofs
go2lean needs ./...                          # list library calls with no model and unsupported constructs
go2lean refute ./mypkg.F 0 '"a"' '[]int{1}'  # prove that F's contract is false for this input
go2lean run-diff ./mypkg                     # run Go and the Lean model on the same inputs
go2lean explore ./mypkg                      # search concurrent programs for a deadlock or panic
go2lean gen ./mypkg                          # translate only; add a proof stub per new function
```

## What it supports

go2lean supports most everyday Go:
- integers, strings, structs, slices, maps and pointers;
- generics, interfaces, closures, errors and `defer`;
- goroutines, channels and mutexes;
- models of common `strings`, `strconv`, `fmt`, `sort`, `slices`, `errors`, `time`, `regexp` and `net/url` functions.

Code it can't translate yet goes behind a `//lean:trusted` contract. [docs/subset.md](docs/subset.md) has the full list, and `go2lean needs` tells you what your own code uses.

## Documentation

- [Tutorial](docs/tutorial.md): verify your first functions, step by step.
- [Contracts](docs/contracts.md): the `//lean:` comments and the expression language.
- [Supported Go](docs/subset.md): what translates, and the rules for shared memory.
- [Trust](docs/trust.md): what a proof means, and what you must trust.
- [Using go2lean with an agent](docs/agents.md): a workflow for coding agents that add contracts and proofs.
- [Contributing](CONTRIBUTING.md): the repository layout, and how to build and test.
- [PLAN.md](PLAN.md): the design and the roadmap.

## Licence

MIT. See [LICENSE](LICENSE).
