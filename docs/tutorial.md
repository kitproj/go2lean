# Tutorial: verify your first Go functions

This tutorial verifies two small functions and one concurrent program. Each output below is from a real run.

You need Go, and Lean 4 with `elan` (`curl https://elan.lean-lang.org/elan-init.sh -sSf | sh`). `go2lean init` writes the Lean version (`lean-toolchain`), and `elan` installs it at the first build.

## 1. Install go2lean and make the Lean project

The best way is to add go2lean as a tool of your Go module (Go 1.24 or later). Then `go.mod` records its version, and you and CI use the same version:

```sh
go get -tool github.com/kitproj/go2lean/cmd/go2lean@latest
```

Then the command is `go tool go2lean`. In this tutorial, `go2lean` means `go tool go2lean`. You can also get a binary from the [releases](https://github.com/kitproj/go2lean/releases), or `go install github.com/kitproj/go2lean/cmd/go2lean@latest`.

In the root of your Go module:

```sh
$ go tool go2lean init
lean/Verify.lean: made
lean/scripts/CheckAxioms.lean: made
lean/.gitignore: made
lean/lean-toolchain: made
lean/lakefile.toml: made
Next: add //lean: contracts to your Go functions, then go2lean check ./...
```

`lean/lakefile.toml` requires the `Go2Lean` Lean library at the version of your `go2lean` (for example `v0.1.1`), so the translator and the library agree. A `go2lean` that you build from a clone uses `main`.

The other commands find the `lean` directory in the current directory or a parent directory (up to the root of the Go module), and the library name (`Verify`) in its `lakefile.toml`. So you can run them from each directory of the module. `./...` means each package of the module that has a `//lean:` comment; go2lean does not translate the other packages.

## 2. Write a contract

`mathx/mathx.go`:

```go
// Package mathx has small integer functions.
package mathx

// Clamp returns x, limited to the range lo to hi.
//
//lean:ensures lo <= result && result <= hi
func Clamp(x, lo, hi int) int {
	if x < lo {
		return lo
	}
	if x > hi {
		return hi
	}
	return x
}
```

A contract is a set of `//lean:` comments in the doc comment of the function. `//lean:ensures` is what is true when the function returns. `result` is the return value. The contract language is Go expressions on mathematical integers, plus `forall`, `exists`, `==>` and `old` (see [contracts.md](contracts.md)).

## 3. Check it

```sh
$ go2lean check ./mathx
...
The Go functions with errors:
mathx.go:7: Clamp: the proof of its contract failed
    Verify/Proofs/Mathx.lean:15: go_verify could not prove this condition. Write its proof by hand in the proof file, or correct the contract or the code.
```

`check` translates the package to `lean/Verify/Gen/Mathx.lean`, writes a proof stub to `lean/Verify/Proofs/Mathx.lean` (one time only), and builds the Lean project. The proof failed, and Lean is correct: when `lo > hi`, no result can be in the range. The contract must say that the caller gives `lo <= hi`:

```go
//lean:requires lo <= hi
//lean:ensures  lo <= result && result <= hi
```

Now `check` passes. The proof is about the Lean model of `Clamp`, for all the `int` values that satisfy `//lean:requires`.

If `check` says that a library function has no model, or that a construct is unsupported, run `go2lean needs ./...`. It lists all of them at one time, in the code that the contracts reach, with the count and the positions of each one. `go2lean needs -all ./...` does the same for all the code of the packages.

Some constructs are unsupported because two names can share memory (see "Shared memory" in `docs/subset.md`). For each of them, `needs` also gives the rule of the design `docs/design/shared-memory.md` that would accept the use, and a last section counts the uses by rule:

| Rule | The use | Design |
|---|---|---|
| `alias` | A new name for a known place: `p := &x`, `n := l.head`, `b := a[i:j]`. | 3.2 |
| `borrow` | A place as the argument of a call that writes it: `sort.Ints(a[:k])`, `fill(s.items)`, `parse(&cfg)`, `s.logger.Print(…)`. The translator accepts these now (issue #85), so no use has this rule; a place that it cannot write back is `unclassified`. | 3.3 |
| `move` | The first name is not used after the copy: `b := a` and no use of `a` after it, `a = a[1:]`, `return &x`. | 3.4 |
| `copy-not-written` | Neither name is written. | 3.4 |
| `summary` | The use needs a fact about a function: a parameter that it keeps, or a result that is a place of a parameter (`return l.head`). `&x` as an argument that the call only reads is here: the function could keep the pointer. | 3.5 |
| `list-walk` | A pointer that walks a list (`p = p.Next`) in a function that writes. | 3.6 |
| `level-2` | Two names that live on, or that the program chooses at run time: a pointer comparison, a pointer that goes into a field while the first name is still used, a place that is not the same on all paths. | 4 |
| `not-shared` | No memory is shared, but the translation is missing: `a = append(a, b...)`, `append([]T(nil), a...)`. | |
| `unclassified` | The check cannot tell, or no rule of the design accepts the use (two slices of one array, both written; a map of slices). | |

The rule is a guess of a simple check at the place of the error. It reads the function and nothing else: the order of the text, the variables that each statement writes, and the loops around the statement. It does not change what `check` accepts. One place can have two reasons. `-json` gives the counts in `rules` of each construct and in `sharedMemory`.

## 4. A loop

```go
// Sum returns the sum of the numbers 0, 1, ..., n-1.
//
//lean:requires 0 <= n && n <= 1000000
//lean:ensures  2*result == n*(n-1)
func Sum(n int) int {
	s := 0
	//lean:invariant 0 <= i && i <= n && 2*s == i*(i-1)
	//lean:decreases n - i
	for i := 0; i < n; i++ {
		s += i
	}
	return s
}
```

A loop needs an invariant (true before each iteration) and a measure that gets smaller in each iteration (`//lean:decreases`), so that the proof also shows that the loop stops.

`check` fails on `Sum`. The build output shows the condition that `go_verify` could not prove. Its goal has `(s.toInt + i.toInt).bmod (2 ^ 64)`: the proof must show that `s += i` does not overflow. The invariant gives a bound on `s` only through a multiplication, and the automatic proof uses linear arithmetic. So add a linear bound:

```go
	//lean:invariant 0 <= i && i <= n && 2*s == i*(i-1)
	//lean:invariant 0 <= s && s <= i*1000000
```

Now there is no overflow condition, but one condition stays: after one iteration, `2*(s+i) == (i+1)*i`. This is algebra, not linear arithmetic. Write its proof in `lean/Verify/Proofs/Mathx.lean`. `go2lean gen` does not change this file after it makes it:

```lean
theorem Sum.correct : Sum.spec := by
  intro n
  vcgen [Sum]
  all_goals go_auto
  -- One iteration: s + i keeps the invariant 2*s == i*(i-1).
  case vc3 =>
    have key : (i.toInt + 1) * (i.toInt + 1 - 1) = i.toInt * (i.toInt - 1) + 2 * i.toInt := by
      grind
    go_norm
    all_goals (rw [key]; omega)
go_spec Sum.correct
```

`vcgen` makes the verification conditions, `go_auto` proves all of them that it can, and the `case` proves the one that stays (its name, `vc3`, is in the build output).

```sh
$ go2lean check ./mathx
./mathx → lean/Verify/Gen/Mathx.lean
Build completed successfully (35 jobs).
checked 6 theorems, 0 with sorry or other axioms
checked 2 contracts, 0 without a proof
```

The last two lines are the axiom check: no proof uses `sorry` or an axiom that is not permitted, and each contract has a proof.

## 5. Compare the model with Go

The proof is about the Lean model. `run-diff` runs the Go functions and their models on the same inputs (edge values such as `MinInt64`, and random values), and compares the results:

```sh
$ go2lean run-diff ./mathx
./mathx: 80 calls, 0 with different results
```

## 6. A concurrent program

`//lean:system` on a function makes it and its goroutines into a state machine. `//lean:terminates` asks for a proof that every execution ends.

```go
//lean:system
//lean:terminates
func Run() {
	var mu sync.Mutex
	var wg sync.WaitGroup
	out := make(chan int, 3)
	for i := 0; i < 3; i++ {
		wg.Add(1)
		go worker(i, &mu, &wg, out)
	}
	wg.Wait()
	close(out)
	for range out {
	}
}

func worker(id int, mu *sync.Mutex, wg *sync.WaitGroup, out chan<- int) {
	defer wg.Done()
	mu.Lock()
	out <- id
	mu.Unlock()
}
```

First search all the interleavings:

```sh
$ go2lean explore ./locks
./locks: Run: no deadlock and no panic in 250 reachable states
```

Then prove it. `go2lean check ./locks` writes three proofs: `Run.safe` (no deadlock and no panic, in every schedule), `Run.terminates` (every execution ends), and `Run.locksGranted` (a goroutine that waits at `mu.Lock()` gets the lock: a `leads_to` property). The kernel checks them in a few seconds.

If you remove `mu.Unlock()`, `explore` prints the steps to the deadlock, with Go positions:

```
./locks: Run: DEADLOCK
after 12 steps:
  goroutine 0 (Run): locks.go:16
  ...
  goroutine 1 (worker): locks.go:34
the goroutines that cannot continue:
  goroutine 0 (Run) at locks.go:23
  goroutine 2 (worker) at locks.go:31
  goroutine 3 (worker) at locks.go:31
```

## 7. In CI, and with go generate

`go tool go2lean check ./...` translates each package with contracts, builds the Lean project and checks the proofs. It exits with a status that is not zero when a proof fails, so it can be a CI step:

```yaml
- run: go tool go2lean check ./...
```

CI needs Lean too: install `elan` as in the first step.

Cache the Lean toolchain and `lean/.lake`. Without the cache, each run downloads Lean, and builds the `Go2Lean` library and all your proofs again. With the cache, Lean and the `Go2Lean` library come from the cache, and `lake build` builds again only the modules that are not up to date. This is a full GitHub Actions job:

```yaml
jobs:
  verify:
    runs-on: ubuntu-latest
    steps:
      - uses: actions/checkout@v4
      - uses: actions/setup-go@v5
        with:
          go-version-file: go.mod
      - name: Install elan
        run: |
          curl -sSfL https://elan.lean-lang.org/elan-init.sh | sh -s -- -y --default-toolchain none
          echo "$HOME/.elan/bin" >> "$GITHUB_PATH"
      - uses: actions/cache@v4
        with:
          path: |
            ~/.elan/toolchains
            lean/.lake
          key: lean-${{ hashFiles('lean/lean-toolchain', 'lean/lakefile.toml') }}-${{ hashFiles('**/*.go', 'lean/**/*.lean') }}
          restore-keys: lean-${{ hashFiles('lean/lean-toolchain', 'lean/lakefile.toml') }}-
      - run: go tool go2lean check ./...
```

The first part of the key changes when the Lean version or the version of the library changes. Then the job starts with no cache. The second part changes when the Go code or a proof changes. Then the job restores the most recent cache with the same first part, and saves a new cache at the end.

Do not skip the job when only Go files change. `check` translates the Go code again, so a change to a Go file can make a proof fail. You can skip the workflow for changes that cannot change a proof, for example documentation:

```yaml
on:
  pull_request:
    paths-ignore: ['**.md', 'docs/**']
```

But if the job is a required status check, do not do this. GitHub keeps the checks of a skipped workflow in "Pending", and the pull request cannot merge.

If you want `go generate` to make the Lean files, add this line to a package. It is optional: `check` translates the package too.

```go
//go:generate go tool go2lean gen .
```

`go generate ./...` then writes `lean/Verify/Gen/<Package>.lean`, and a proof stub when there is none.

## Next

- [contracts.md](contracts.md): the contract language.
- [subset.md](subset.md): the Go that go2lean translates, and its limits.
- [trust.md](trust.md): what a proof means, and what you must trust.
- `examples/`: verified examples, from integer functions to an LRU cache and a worker pool.
