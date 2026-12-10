# go2lean: project plan

Status: draft 11, 2026-12-07, with the M0 to M7 results, issue #12, unicode/utf8, string functions and tranche 1 of the library models (sections 8.1 to 8.12). All the milestones are done. Alex can overrule each line that starts with "Decided:".

## 1. Goal

`go2lean` is a tool that translates Go source code into Lean 4.
The Lean code is a model of the Go code.
You write specifications as comments in the Go file.
Lean checks the proofs.
The Go file stays valid Go, and the usual Go compiler builds it.

The result is verifiable Go code: a `go2lean check` command passes only if Lean accepts all the proofs.

## 2. Prior work, and what we take from it

| Tool | What it does | What we take |
|---|---|---|
| VeGo (arXiv 2608.22630) | Contracts in Go comments. The `vegop` engine checks them. Made for education. | Contracts in comments. Files stay valid Go. A simple command-line workflow. |
| TLA+ / PlusCal | A system is a state machine: `Init`, `Next`, invariants, temporal properties. A model checker finds counterexamples. | The model for goroutines and channels. Check a bounded model first, then prove. |
| Aeneas (Rust to Lean) | Translates safe Rust to pure functional Lean. | Translate to pure functions when the code permits it. Keep the Lean output readable. |
| Goose (Go to Rocq) | Translates a Go subset to GooseLang. Proofs use separation logic (Perennial, Iris). | A defined Go subset. The translator is written in Go and uses `go/types`. |
| Gobra (Go to Viper) | Separation logic contracts, SMT automation. | The contract vocabulary: `requires`, `ensures`, `invariant`. |
| Lean `Std.WP` and `vcgen` | Hoare triples, loop invariants and a verification condition generator for monadic Lean programs. | The proof engine. We do not write our own. (`Std.Do` and `mvcgen` are deprecated in Lean 4.36; see section 8.1.) |

A general Go to Lean 4 translator does not exist at this time.
The nearest tool is `reilabs/lean-circuit-compiler`, which translates only gnark circuits.

## 3. How it works

```mermaid
graph LR
  A[Go source with //lean: comments] --> B[Frontend: go/packages, go/types]
  B --> C[Core IR]
  C --> D[Lean emitter]
  D --> E[Generated Lean: definitions and theorem statements]
  F[Proof files, written by a person or an agent] --> G[lake build]
  E --> G
  H[Go2Lean Lean library: semantics, tactics] --> G
  G --> I[Pass or fail, with Go source positions]
```

### 3.1 Example

This is the M0 form. The files are `examples/abs/abs.go`, `lean/Examples/Gen/Abs.lean` and `lean/Examples/Proofs/Abs.lean`.

Go input:

```go
//lean:requires x != math.MinInt64
//lean:ensures  result >= 0
func Abs(x int64) int64 {
	if x < 0 {
		return -x
	}
	return x
}
```

Generated Lean (`Gen/Mypkg.lean`, the tool overwrites it):

```lean
def Abs (x : Int64) : GoM Int64 := do
  if x < 0 then
    return -x
  return x

def Abs.spec : Prop :=
  ∀ x : Int64, x ≠ Int64.minValue →
    ⦃ True ⦄ Abs x ⦃ fun result => result ≥ 0 ⦄
```

Proof file (`Proofs/Mypkg.lean`, the tool creates it one time and then does not change it):

```lean
theorem Abs.correct : Abs.spec := by
  intro x _
  go_verify [Abs]   -- our tactic: vcgen, then omega / grind / bv_decide
```

Without the `requires` line, the proof fails, because `-MinInt64` overflows.
`bv_decide` gives the counterexample `x = -9223372036854775808`, and the proof
file also proves that the contract without `requires` is false.
This is the type of defect that the tool must find.

A Go loop becomes a Lean `while` loop. The `//lean:invariant` and
`//lean:decreases` comments become the `invariant` and `decreasing` clauses,
which Lean removes when it runs the code:

```lean
  while lo < hi
    invariant done => … ∧ (done → ¬ lo < hi)
    decreasing (hi.toInt - lo.toInt).toNat
  do
    let mid := lo + (hi - lo) / 2
    …
```

### 3.2 Design decisions

- Decided: the translator is written in Go, because `go/parser`, `go/types` and `go/packages` give a correct frontend at no cost.
- Decided: translate from the typed AST, not from SSA, because the Lean output must look like the Go source. People must read it to prove things about it.
- Decided: a shallow embedding. Go functions become Lean functions in a monad `GoM` (`Except GoError` in M0; heap state comes in stage C), because then `vcgen`, `omega`, `grind` and `bv_decide` work directly.
- Decided: each loop must have a `//lean:decreases` measure, so each proof is a proof of total correctness. A proof that a function does not panic also proves that it terminates.
- Decided: pure Go functions (no heap, no panic possible) become pure Lean functions, because their proofs are much shorter.
- Decided: Go integers are fixed-width (`Int64`, `UInt8`, …) with wrap-around, because that is the Go specification. Overflow becomes a proof obligation only when the contract needs it.
- Decided: a panic is a failure. Each proof also shows that the function does not panic (index range, nil, division by zero), unless a `//lean:may_panic` comment says otherwise.
- Decided: specifications are Go boolean expressions (`go/parser.ParseExpr`), plus `result`, `old(e)`, `forall` and `exists`. For anything more, write a Lean theorem in the proof file.
- Decided: generated files and proof files are separate, because a new generation must not delete proofs. If the Go code changes, the proof breaks, and that is correct.
- Decided: unsupported Go gives an error with the source position. The tool never drops code silently, because a silent drop makes the proof false.
- Decided: `sorry` and new axioms make `go2lean check` fail. Only `propext`, `Classical.choice` and `Quot.sound` are permitted. A `bv_decide` proof adds a native-code axiom (it trusts the compiled SAT proof checker), so it is not permitted by default; use it to find counterexamples.

### 3.3 What you must trust

1. The Lean kernel.
2. The `Go2Lean` Lean library: our model of Go semantics.
3. The translator.

Items 2 and 3 are not proved. We decrease the risk with differential tests:
the generated Lean is executable, thus we run the Go code and the Lean code on the same inputs (Go fuzzing) and compare the results.
We also run the applicable parts of the Go specification tests through the translator.

## 4. Go subset, by stage

| Stage | Go features |
|---|---|
| A. Pure | `bool`, integers, constants, `if`, `for`, `switch`, functions, multiple results, structs as values |
| B. Data | arrays, slices, strings (read only), maps, `range`, `append`, `len`, `cap`, panics, `error` values, methods with value receivers |
| C. Heap | pointers, pointer receivers, slice aliasing, `new`, `make`, closures, `defer` |
| D. Abstraction | interfaces, generics, embedded structs, packages and imports, standard library models (`sort`, `strings`, `math/bits`, `errors`) |
| E. Concurrency | goroutines, channels, `select`, `sync.Mutex`, `sync.WaitGroup`, `context` |
| Not planned | `unsafe`, cgo, reflection, assembly, data races as defined behaviour |

Stage C is the difficult one. Slices share memory, thus a write through one slice changes a different slice.
Plan: stages A and B use value semantics and the tool rejects code where aliasing is visible.
Stage C adds an explicit heap in `GoM` and ownership rules that keep most proofs free of heap reasoning.
If that is not sufficient, we add separation logic (`iris-lean`).

## 5. Concurrency: the TLA+ part

- The tool makes a state machine from each concurrent program: a state (shared variables, channel buffers, one program counter for each goroutine), `Init`, and `Next`.
- Each channel operation, lock operation and shared memory access is one atomic step.
- You write properties as comments:
  - `//lean:always <expr>` is a safety invariant.
  - `//lean:eventually <expr>` and `//lean:leads_to <p> <q>` are liveness properties (later).
  - Deadlock freedom is checked by default.
- Two methods to check a property:
  1. Bounded check: Lean runs the state machine for all interleavings up to a limit and gives a counterexample trace with Go source positions. This is fast and needs no proof.
  2. Proof: an inductive invariant (`Init → Inv`, `Inv ∧ Next → Inv'`). This is valid for all sizes.
- The memory model is sequentially consistent. The tool must also prove that there are no data races, because a Go program with a data race has no defined behaviour.

## 6. Command-line interface

```
go2lean init            make the Lake project and pin the Lean toolchain
go2lean gen ./...       translate packages, write Gen/*.lean, make missing Proofs/*.lean
go2lean check ./...     gen, then lake build; fail on errors, sorry, or axioms
go2lean needs ./...     list the library calls with no model and the unsupported constructs
go2lean run-diff ./...  differential test: Go result against Lean result
go2lean explore ./...   bounded check of concurrent properties (stage E)
```

Errors point to the Go file and line, not only to the Lean file.

## 7. Repository layout

```
cmd/go2lean/          command-line interface
internal/frontend/    load packages, read //lean: comments
internal/ir/          core IR: a small, typed language between Go and Lean
internal/lower/       Go typed AST to IR
internal/emit/        IR to Lean text
lean/Go2Lean/         Lean library: GoM, integers, slices, maps, tactics
testdata/             Go inputs, expected Lean output, expected errors
examples/             verified examples: binary search, sort, ring buffer, LRU, worker pool
docs/                 Go subset reference, specification language, trust statement
```

## 8. Milestones

Each milestone ends with a verified example in `examples/` and passes in CI.

| # | Result | Exit test |
|---|---|---|
| M0 | Skeleton: Go module, Lake project, CI, golden test harness. A manual Lean model of `Abs` and binary search to prove that the encoding works before we write the translator. | `lake build` passes; the two proofs are complete. |
| M1 | Stage A translator and `go_verify` tactic. | `Abs`, `Gcd`, `IsPrime`, integer square root are verified from Go source. |
| M2 | Loops with `//lean:invariant` and `//lean:decreases`; stage B data. | Binary search and insertion sort are verified (sorted, permutation, no panic). |
| M3 | Differential test (`run-diff`); error messages with Go positions; `go2lean init`. | A deliberate translator defect is found by `run-diff`. |
| M4 | Stage C heap: pointers, aliasing, methods with pointer receivers. | Ring buffer and linked list are verified. |
| M5 | Stage D: interfaces, generics, packages, first standard library models. | An LRU cache with `container/list` behaviour is verified. |
| M6 | Stage E: state machine extraction, `explore`, invariant proofs. | A worker pool: bounded check finds a seeded deadlock; the corrected version is proved deadlock-free. |
| M7 | Liveness properties; documentation; first release. | A mutual exclusion example with `leads_to` is proved. |

M0 has the most important risk: it shows if `vcgen` proofs of Go-shaped code are short enough.
If they are not, we change the encoding before we write the translator.

### 8.1 M0 results (issue #1)

- The encoding works. `Abs` and binary search (sorted input, correct partition, no panic, termination, no overflow in `lo + (hi-lo)/2`) are proved. All proofs use only the three standard axioms.
- Proof size. `Abs`: 2 lines, all automatic. Binary search: the tactics prove 8 of 10 verification conditions. The other 2 are the loop steps that use the sorted order, about 8 lines each, written by hand.
- Lean 4.36 deprecates `Std.Do` and `mvcgen`. The replacement is `Std.WP` and `vcgen`, which are experimental. The project uses `Std.WP`, and turns on `experimental.vcgen` and `experimental.intrinsic` in `lakefile.toml`. This is a risk (section 9).
- Lean 4.36 has `while … invariant … decreasing … do`. A Go `for` loop maps to it one to one, so the generated Lean looks like the Go code. M0 first had its own loop combinator; it was removed because the native loop needs less trusted code.
- Integer facts need a normalisation step, `go_norm`: move `Int64` to `Int`, remove each `bmod` (wrap-around) where `omega` shows there is no overflow, and add the range of each `Int64` variable. The range of a slice length (less than 2^63) must be in the context; the translator must add it for each slice parameter.
- `grind` fails with a time-out when `bmod` terms with 2^64 are still in the goal. After `go_norm` it is fast.
- `lake build` passes with `sorry`. Only the axiom check (`lean/scripts/CheckAxioms.lean`) finds it, so CI runs both.

### 8.2 M1 results (issue #2)

- `go2lean gen` and `go2lean check` translate a package. The exit test passes: `Abs`, `Gcd`, `IsPrime` and integer square root are proved from Go source, and all of them by the default proof stub, with no proof written by hand. The `features` example proves 12 more contracts (structs, `switch`, multiple and named results, parallel assignment, shadowing, conversions, `&&` that must not evaluate a division by zero, bit operations, calls).
- Decided: contracts use mathematical integers (`x` is `x.toInt`), because a contract states what the program must compute, and overflow is what the proof must find in the code.
- Decided: each function returns `GoM`, also a function that cannot panic, because one form is simpler to translate and to prove. Pure functions can come later if proofs need them.
- Decided: no separate IR package yet, because Lean `do`-notation is close to Go. An IR comes when the heap (#5) or concurrency (#7) needs it.
- Decided: arrays and strings move from stage A to stage B (#3), with slices, because they need the same index model.
- Decided: every function gets a contract and a proof obligation (at least: no panic, and termination), because a function without one is a function that is not verified.
- The default proof, `go_verify`, now has three helper tactics: `go_nowrap` (remove wrap-around where `omega` proves that there is no overflow), `go_divmod` (facts about `x / y` and `x % y`) and `go_square` (facts about `a * a`). With these, the exit-test proofs are automatic.
- A `return` or `break` in a loop also ends the loop with `done = true`, so the translator states "the condition is false at the end" only for loops without them.
- A loop condition that divides by a variable becomes `while true … if ¬ cond then break`, because the division can panic.
- `go_spec F.correct` registers a proved contract, so that the proof of a function uses the contracts of the functions that it calls, not their code.

### 8.3 M2 results (issue #3)

- The exit test passes: binary search and insertion sort are translated from Go and proved. Binary search: sorted input gives the first index with `a[i] >= target`. Insertion sort: the result is sorted, is a permutation of the input, and has the same length. Both have no panic, no overflow, and loops that terminate.
- Proof size: the default stub proves most conditions. Binary search needs about 35 lines by hand, insertion sort about 90. The hand-written parts are the steps that use a `forall`: instantiate the old invariant at two or three indices, and `omega` does the rest.
- Decided: a slice parameter that the function writes is in-out: the Lean function returns its final value and the caller assigns it back, because this is the same as Go when no other slice shares the memory, and the translator rejects the code where memory can be shared (see the README). Shared memory is #5.
- Decided: `a[i], a[j] = a[j], a[i]` becomes `Slice.swap`, because its spec includes the permutation fact that a proof of a sort needs.
- Decided: a `range` loop becomes a counted `while` loop, with automatic invariants (`0 ≤ i ≤ n`, `len(a) = n`) and an automatic termination measure.
- Decided: maps, strings, `error` values and `//lean:may_panic` move to #12, because the exit test does not need them and #5 to #8 are more important for the goal.
- `forall`, `exists`, `==>`, `old` and `perm` are rewritten to calls of declared Go functions, so that `go/types` checks contracts with the same rules as code.
- `grind` runs out of time on these quantified goals; `omega` with explicit instances is fast.

### 8.4 M3 results (issue #4)

- `go2lean run-diff` runs each translated function in Go and in Lean on the same inputs and compares the results, panics included. On the examples, over 2000 calls agree. A new `semantics` example has the edge cases of Go integer arithmetic (wrap-around, `MinInt64 / -1`, the sign of `%`, shifts, conversions); 900 calls on edge inputs agree.
- The exit test passes: with a translator defect put in on purpose (`<` as `≤`), `run-diff` finds `Clamp(0, 0, 1)`: Go `(0, false)`, Lean `(0, true)`.
- The first version did not find the defect: random inputs are rarely equal, and a comparison changes only at equality. Decided: the input generator reuses an earlier argument's value with probability 1/4, because most differences are at a boundary.
- Decided: the Go side is a test file added with `go test -overlay`, because then the package directory does not change and unexported functions can be called.
- Decided: the Lean side runs the model in a temporary file with only the Go2Lean library, because then it also tests a model from a translator with a defect.
- `go2lean check` maps a failed proof to the Go function and position (the generated doc comment has the position).
- `go2lean init` makes a Lake project that requires this repository's `lean/` package.
- Documents: `docs/contracts.md`, `docs/subset.md`, `docs/trust.md`.
- A function with a loop gets small inputs in `run-diff`, because the Lean interpreter is slow (a loop of 3·10^9 iterations is not possible).

### 8.5 M4 results (issue #5)

- The exit test passes: a ring buffer (`New`, `Push`, `Pop`, `Len`) and a linked list (`PushFront`, `PopFront`, `Len`, which walks the list) are verified, all by the default proof stubs, with no proof written by hand.
- Decided: a pointer is a value with one owner (`Option T`), and the translator enforces ownership rules, because then the proofs stay free of heap reasoning, as the plan wanted. Separation logic is not necessary for these examples. Structures with more than one owner (doubly linked lists, graphs) are not supported yet.
- Decided: a method with a pointer receiver that writes through it returns the final receiver, like the in-out slices of M2.
- The proof found a real overflow in the first ring buffer: `(start + n) % len(buf)` overflows when `len(buf) > 2^62`. The example now computes `start - (len - n)`, which cannot overflow.
- The default proof got stronger: `go_heap` (split conjunctions, use `p = some v` and `p = none`, substitute pointer and struct values), `go_fieldbounds` (ranges of fields), `go_inst` (instances of the element facts of a slice update at the indices that the goal reads), `go_tmod`, and more remainder facts in `go_divmod`.
- `defer` at the top level of a function: the call runs before each `return`. Closures move to #6.
- The differential test does not cover functions with pointers yet.

### 8.6 M5 results (issue #6)

- The exit test passes: a generic LRU cache (`New`, `Get`, `Put`, `Len`) is verified: the capacity is never exceeded, and `Get` and `Put` find and store the value for the key. About 15 lines of the proof are by hand: one loop step with a `forall`, and the witness of an `exists`.
- Decided: the LRU cache does not use `container/list`, because a doubly linked list has two owners for each node, which the ownership rules of M4 reject. Each entry has the time of its last use, and `Put` removes the entry with the oldest time.
- Generics: type parameters with the constraints `any` and `comparable` become implicit Lean type parameters with `Inhabited` and `DecidableEq` instances.
- Decided: an interface is a closed sum type of the struct types of the package that implement it, because then a proof can do a case analysis on it. Values of other packages cannot be in it.
- Decided: `//lean:trusted` makes a contract an axiom, and the axiom check lists it, because code that go2lean cannot translate (closures, other libraries) must not stop the proof of the code that calls it, and a trusted contract must never be hidden.
- `sort.Ints` has a Lean model with a proved spec (sorted, a permutation, the same length), built on `List.mergeSort`.
- Calls to other packages of the program: the generated file imports the other model, and the proof file imports the other proofs, so the contracts of the other package are used.
- The default proof got `go_auto` (the automatic steps, which leave a goal for a proof by hand) and a step that splits a conjunction in the goal.
- Not done: embedded structs, interfaces of other packages, other constraints, closures, and most of the standard library.

### 8.7 M6 results (issue #7)

- The exit test passes. `go2lean explore` finds the seeded deadlock of the worker pool, and prints the steps to it with the Go positions of the blocked goroutines (`wg.Wait()` and the send of a result). The corrected pool is proved deadlock-free and panic-free for all interleavings.
- Decided: the model is a small instruction language in Lean (`Go2Lean.Conc`), with one interpreter, because then one soundness theorem covers every program, and the translator stays simple.
- Decided: the proof is a check of all reachable states that the Lean kernel computes (`decide +kernel`), plus one theorem, `check_sound`: if the set of states has the initial state, is closed under steps and has no bad state, then no reachable state is bad. This is in place of the inductive invariants of the plan, because it needs no invariant by hand, and it adds no axiom (unlike `native_decide`). It works when the state space is small.
- Decided: the local steps of a goroutine (assign, jump) run at once with its next visible step, because they cannot change what the other goroutines can do. The worker pool has 228 states in place of 1415, and the kernel check takes about 15 seconds in place of more than 10 minutes.
- Decided: the program ends when the `//lean:system` function returns, as in Go. A goroutine that is blocked then is a leak, not a deadlock.
- The goroutines share no memory, so there are no data races. Not done: `select`, shared memory, `//lean:always` properties.

### 8.8 M7 results (issue #8)

- The exit test passes. `examples/mutex` has three workers that take a `sync.Mutex`. `Run.locksGranted` proves a `leads_to` property: a goroutine that waits at `mu.Lock()` gets the lock. It is a corollary of `Run.terminates`: every execution ends with each goroutine at its end, in every schedule.
- Decided: liveness is proved through termination (`//lean:terminates`), because a terminating state machine needs no fairness assumption, and the check is a ranking: each state gets a layer, and each step goes to a lower layer. `Conc.Eventually` and `Conc.LeadsTo` are defined for all programs, so general `leads_to` contracts and fairness can come later without a change to the model.
- Decided: the kernel checks a certificate in place of the full search. Compiled code computes the reachable states, their successors and their layers (`conc_cert%`); the kernel checks the list once (`Conc.checkCert`, with `cert_safe` and `cert_terminates`). The mutex proofs (250 states) take about 3 seconds in place of more than 10 minutes, and the worker pool proof is faster too. The code that computes the certificate is not trusted, and no axiom is added.
- Documentation: `docs/tutorial.md`, from a real run in a new project. `context` and `select` are not supported (`docs/subset.md`).
- Release: a tag `v*` builds the `go2lean` binaries for Linux and macOS (amd64 and arm64) and makes a GitHub release. The tag is also the version of the Lean library: `go2lean init` of a release requires `Go2Lean` at that tag, and the release fails if `lean/lakefile.toml` has a different version.
- Not done: general `//lean:eventually` and `//lean:leads_to` contracts, fairness, and programs that run forever. Maps, strings and errors are #12.

### 8.9 Maps, strings and errors (issue #12)

- The exit test passes. `examples/wordcount` counts words in a `map[string]int`: each word is a key, with a count from 1 to `len(words)`, and the map has no more keys than words. `examples/parse` has functions that return an `error` (`Digit`, `DigitSum`), `err.Error()`, a `//lean:may_panic` function, and `range` over the runes of a string.
- Decided: a map is a value with one owner, as a slice is, because then the ownership rules and the in-out parameters of slices apply with no new model of memory. A map of slices, maps or pointers is rejected.
- Decided: `range` over a map uses `GoMap.order`, a permutation that the proofs do not know (`Classical.choose`, with `implemented_by` for the compiled model), because then a proof holds for each order with no change to the loop rules.
- Decided: an `error` is `Option Err`, and only a comparison with `nil` is permitted, because each `errors.New` makes a new pointer in Go.
- Added for contracts: `has(m, k)`, `m != nil`, and `iterations()` in the invariant of a `range` loop.
- The proofs found a real overflow: `DigitSum` overflows on a string of about 2^60 digits, so its contract has a limit on `len(s)`.
- Not done: string operations other than reading, `fmt.Errorf`, `errors.Is`, error types of the package. A `return` in a loop cannot be named by the invariant (see `docs/subset.md`).

### 8.10 A real package: unicode/utf8

- `examples/utf8` is a copy of `unicode/utf8` from Go 1.27.4, with `//lean:` contracts and no change to the code. A Go test checks that it gives the same results as the standard library. All its 15 functions are proved: no panic, the size of a decoded rune is from 0 to 4 and not more than the input, `RuneLen` and `ValidRune` are exact, and `EncodeRune` writes a byte that equals an ASCII rune. 12 proofs are the default proof; 3 have short proofs by hand that use one table fact (`first_len`, checked by the kernel over 256 entries).
- To translate it, go2lean got: package-level variables that no function changes (tables), keyed array literals, indexes of other integer types, slice expressions that only read, `string(p)` and `[]byte(s)`, integer conversions in contracts, and a return in a loop that the invariant can name. Lemmas for bytes (shifts, masks), `uint32(r)`, `byte(r)` and `max` went into the library.
- Decided: a `return` in a loop becomes `ret := some v; break`, with an invariant that `ret` satisfies the contract, because then the proof of each return is where it is, with no change for the user.
- #22 added the rest of the package: append functions (`AppendRune`), `uintptr`, generic functions with union constraints (translated once for each type), 3-index slices, and loop conditions with calls. Now the copy has every function of `unicode/utf8`, and all are proved; `Valid` and `ValidString` use the new `entry(x)` in an invariant (the value of `x` when the loop starts).
- Decided: a function that returns `append(p, …)` is permitted when each caller assigns the result to the same variable, because then no second name can see the shared memory, and the model can stay a model of values.
- Decided: a generic function with a union constraint is translated once for each type in the union, because the operations (index, `len`, slices) differ for each type, and Lean has no type class for "string or byte slice".

### 8.11 String functions: Port.Unstring from Kit

- The exit test passes. `examples/port` is a copy of `Port` and `Port.Unstring` from Kit (`internal/types/port.go`), with no change to the code. Its contract is proved: the error is nil if and only if the string has one or two parts and each part is a decimal numeral from 0 to 65535; then `ContainerPort` is the value of the first part, and `HostPort` is the value of the second part, or `ContainerPort` if there is one part; more than two parts give an error. The proof is about 40 lines by hand: the cases of the code, with the spec of `strconv.ParseUint` on each part.
- The old code (before the fix in Kit) did not check the first error in case 2, so ":8080" gave container port 0 and "70000:80" gave 65535, with no error. The regression test `TestOldUnstringRefuted` (`internal/diff`) translates the old code (`internal/diff/testdata/portold`) and proves in the Lean kernel that its contract is false, with ":8080" as the counterexample. `TestOldUnstringBreaksContract` (`examples/port`) shows the same in Go.
- New in the model: string `+` (`GoString.concat`), and Lean models with proved specs of `strings.Split`, `strings.HasPrefix`, `strings.Index`, `strings.Cut`, `strconv.ParseUint` and `fmt.Errorf` (`lean/Go2Lean/Strings.lean`). `examples/text` calls each one; `run-diff` compares them with Go (440 calls, 0 differences). Contracts can call `strings.Split`, `strings.HasPrefix` and `strings.Index`, and use the new builtin `decimal(s)`.
- Decided: each library function is a Lean model with a proved spec, as `sort.Ints` is, and not a translation of its Go source, because the source of `strings` uses `internal/bytealg`, `unsafe` and assembly.
- Decided: the spec of `strconv.ParseUint` states when the error is nil (the string is a numeral in the base with a value less than 2^bitSize) and that the result is then that value, because the contracts of callers need exactly this. The models stay executable, so that `run-diff` can compare them with Go.
- Decided: the text of a `fmt.Errorf` error, and the `strconv.Quote(s)` part of a `strconv` error, come from `opaque` functions (`sprintfText`, `quoteText`), because then the model is sound (the same arguments give the same text, as in Go) and a proof cannot depend on text that the model does not compute. The compiled model prints a marker, and `run-diff` reads it as any text.
- Decided: the base of `strconv.ParseUint` must be a constant from 2 to 36, because base 0 reads prefixes (`0x`) and `_`, which the model does not have.
- Decided: `strings.Split` panics in the model when it gets 2^63 parts, because Go panics there too (`make` of a length that is not an `int`). So a contract needs a limit on `len(s)`.
- Decided: `decimal(s)` is a contract builtin (the value of a decimal numeral, or -1), because a contract cannot use the two results of `strconv.ParseUint`.
- Decided: the bug is refuted in the Lean kernel, not only shown by a Go test, because then the regression test checks the contract itself.
- Not done: `strings.TrimSpace`, `strconv.ParseInt`, `strconv.Atoi` and `strconv.Itoa`. Note for `ParseInt`: in Go 1.27, `strconv.ParseInt("-5", 10, 1)` returns -1 and a nil error (the range check of a bit size of 1), so a model must copy the code, and its spec needs a bit size of 2 or more.

### 8.12 Library models, tranche 1 (issue #39): probe.go and http_get_action.go from Kit

- New in the model: Lean models with proved specs of `fmt.Sprintf`, `fmt.Sprint`, `strings.Contains`, `strings.HasSuffix`, `strings.TrimPrefix`, `strings.TrimSuffix`, `strings.TrimSpace`, `strings.Join`, `strings.ToLower`, `strconv.ParseInt`, `strconv.Atoi` and `strconv.Itoa` (`lean/Go2Lean/Strings.lean`). `examples/text` calls each one and proves a contract for each; `run-diff` compares them with Go (text: 1080 calls, 0 differences; 10800 calls with `-cases 400`, 0 differences).
- `examples/httpget` is a copy of `HTTPGetAction`, `GetProto`, `GetPort` and `GetURL` from Kit (`internal/types/http_get_action.go`), with no change to the code. Proved: `GetProto` gives "http" for no scheme, else the scheme in lower case; `GetPort` is never 0, gives the port if it is set, else 443 if the scheme in lower case is "https", else 80; `GetURL` does not panic. `URL` and `Unstring` are not there: they use `net/url`.
- `examples/probe` is a copy of `parsePort`, `GetFailureThreshold` and `GetSuccessThreshold` from Kit (`internal/types/probe.go`), with the struct types that they need. Proved: `parsePort` gives the value of a decimal numeral from 0 to 65535, 65535 for a larger numeral, and 0 or 65535 for another string; the thresholds give 20 and 1 for 0, else the value. The other functions are not there: they use `encoding/json`, `net/url` and `time`.
- `envfile.go` from Kit is not verified. `Environ` and `readEnvfile` use `os`, `bufio` and `path/filepath`, and `Envfile` is `type Envfile Strings` with `type Strings []string`: go2lean does not translate type declarations that are not structs, or their methods. We did not change Kit's code to make it fit.
- A bug in Kit: `GetURL` puts the path directly after the port, so a path with no '/' at the start gives a URL that is not valid: `HTTPGetAction{Path: "healthz"}.GetURL()` is "http://localhost:80healthz", and Kit's probe calls `http.Get` on it. `URL` adds the '/'. `TestGetURLPathWithoutSlash` (`examples/httpget`) shows it. The model cannot find it, because it does not know the text of `fmt.Sprintf`.
- A behaviour of Kit to note: `parsePort` ignores the error of `strconv.ParseUint`, and `url.Parse` accepts the port "99999" (it checks only that the port is digits). So a probe of "http://localhost:99999/healthz" probes port 65535 with no error. The contract of `parsePort` states this, and `TestPortOutOfRange` (`examples/probe`) shows it.
- Decided: `fmt.Sprintf`, `fmt.Sprint` and `fmt.Errorf` each have their own `opaque` text function (`sprintfText`, `sprintText`, `errorfText`), because `fmt.Errorf` reads `%w` and `fmt.Sprintf` does not, so the same format and arguments can give different texts.
- Decided: each argument of a `fmt` function is its Go type and its value (`fmtArg "int" n`), and the translator rejects named types and the verbs that print the dynamic type of an error, because an `opaque` function is sound only if the same Lean arguments give the same text in Go. Before this change, `fmt.Errorf("%v", 1)` and `fmt.Errorf("%v", "1")` had the same arguments in the model.
- Decided: `strings.ToLower` is exact for ASCII strings and `opaque` (`toLowerText`) for other strings, because `unicode.ToLower` needs the Unicode case tables, and the ASCII case is what code such as `GetProto` needs.
- Decided: `strings.TrimSpace` is exact for all of Unicode: the model removes the UTF-8 encodings of the 25 runes of `unicode.IsSpace`, at the start and then at the end. This is what Go does, also next to bytes that are not valid UTF-8, because the encoding of a space is valid UTF-8 and Go decodes it the same way there.
- Decided: `strconv.ParseInt` and `strconv.Atoi` copy the steps of Go's code (sign, `ParseUint`, the range check with the value from a range error of `ParseUint`), because of the case of a bit size of 1: `ParseInt("-5", 10, 1)` gives -1 and a nil error. The spec (`Strconv.parseIntWith_spec`) is for a bit size from 2 to 64 (or 0); `examples/text` (`ParseInt1`) lets `run-diff` check the case of 1.
- Decided: `Atoi` is `ParseInt(s, 10, 0)` with "Atoi" in the error, because Go's fast path gives the same results.
- Decided: contracts can call `strings.Contains`, `strings.HasSuffix`, `strings.TrimPrefix`, `strings.TrimSuffix`, `strings.TrimSpace` and `strings.ToLower`, because with `decimal` they state signed numbers (`strings.HasPrefix(s, "-")` and `decimal(strings.TrimPrefix(s, "-"))`) without a new builtin.
- Fixed on the way: `Slice.ofList` proves its length bound with `simp` when `decide` cannot (a slice literal with variables, such as `[]string{a, b}`), and `run-diff` makes no `GoShow` instance for a struct with a pointer field (`Probe`).
- Not done: `strconv.Quote`, base 0, `%w` as a wrapped error, and the other functions of #40 to #44.

### 8.13 Library models, tranche 2 (issue #40): errors.Is, errors.As, errors.Join and %w

- New in the model: `Err` keeps the errors that an error wraps and the identity of a sentinel (`lean/Go2Lean/Str.lean`). `lean/Go2Lean/Errors.lean` has Lean models with proved specs of `errors.Is`, `errors.As`, `errors.Unwrap` and `errors.Join`, and `err == ErrX`. `fmt.Errorf` with one `%w` (`errorfW`) and with more (`errorfWs`) wraps its arguments. A `strconv` error wraps `strconv.ErrSyntax` or `strconv.ErrRange`, as in Go. A struct type of the package with an `Error() string` method is an error type: the translator makes an `ErrType` instance for it, and a value of it can be an `error`.
- `examples/errs` uses each one, with a contract for each function. Proved, for example: `Find` gives `ErrEmpty` for an empty key and an error that wraps `ErrNotFound` for a key that is not there; `Lookup` puts the error of `Find` in a `KeyError`, and `errors.Is` still finds the sentinel through it; `LookupCode` gets the code back from a `KeyError` that `%w` wraps, with `errors.As`; `errors.Is` on two `%w` verbs and on `errors.Join` finds each sentinel that is not nil; `errors.As` on `errors.Join` and on two `%w` verbs finds the first value of the type, depth first (`FirstCode`, `SecondCode`), also through the `Unwrap` method of another error type (`NestedCode`). Three proofs (`Find`, `Lookup`, `NestedCode`) are a few lines by hand; the others are `go_verify`. `run-diff` compares the models with Go (errs: 1040 calls, 0 differences; the texts of `errors.Join` and of an error type are compared exactly).
- Contracts can use `errors.Is(err, ErrX)` and `err == ErrX`.
- Decided: the identity of a sentinel is its full Lean name (such as `Examples.Errs.ErrNotFound`), because the model has no pointers, and two packages of a Lean project have two Lean modules, so no two sentinels have the same name. The import path is not known to the translator (it type-checks the package with its name as its path).
- Decided: only a package-level `var ErrX = errors.New("…")` that no function changes is a sentinel. Each other `errors.New` makes an error with no identity, and the translator permits only nil and sentinels as the target of `errors.Is` and as an operand of `==`. With these targets the model is exact: two calls of `errors.New` are different errors, and an error with the same text is not the sentinel (`NewIsNotSentinel`). A target that is any error would need pointer identity in the model.
- Decided: `errors.Is` and `errors.As` walk the error and then the errors that it wraps, depth first, in the order of Go (`Err.chain`). `errors.Unwrap` gives nil for `errors.Join` and for two or more `%w`, because these have an `Unwrap() []error` method in Go.
- Decided: an error type is a struct of the package with value receivers, with fields of integer, `bool`, `string` and `error` types, and no `Is` or `As` method. `ErrType` puts the fields of the value in the error, so that `errors.As` can give the value back (`ofFields_fields`). The text and the wrapped error come from the `Error` and `Unwrap` methods (`GoM.valueD`); this is sound because the proof of each method shows that it does not panic, and the translator rejects `//lean:may_panic` on them.
- Decided: `errors.As(err, &v)` must be the condition of an `if`, an assignment, a statement or a `return`, because the call writes `v`: the translator puts the call before the statement and writes `v` there. In `a && errors.As(err, &v)` Go does not always make the call, so the translator rejects it.
- Decided: the type `error` is `Option Go2Lean.Err` in the generated code, because a field named `Err` (common in Go) hides `Err` in the methods of its struct.
- Decided: a struct with an `error` field has no `DecidableEq`, and `==` on it is rejected, because Go compares the errors by pointer.
- Not done here: pointer receivers and the errors of other packages (see 8.19), `errors.As` with a target of an interface type, a target of `errors.Is` that is not a sentinel, and error types with `Is`, `As` or `Unwrap() []error` methods.

### 8.14 Library models, tranche 3 (issue #41): the other strings and strconv functions

- New in the model: Lean models with proved specs of `strings.Replace`, `strings.ReplaceAll`, `strings.SplitN`, `strings.EqualFold`, `strings.Fields`, `strings.Repeat`, `strings.LastIndex`, `strings.IndexByte`, `strings.Count`, `strings.ToUpper`, `strings.Trim`, `strings.TrimLeft`, `strings.TrimRight`, `strconv.FormatInt`, `strconv.FormatUint`, `strconv.ParseBool`, `strconv.FormatBool` and `strconv.Quote`, base 0 of `strconv.ParseUint` and `strconv.ParseInt`, and the conversions `[]rune(s)`, `string(runes)` and `string(r)` (`lean/Go2Lean/StringsMore.lean`).
- Each `Std` spec gives the facts that contracts use, so `go_verify` proves most contracts with no help: for example the number of parts of `SplitN`, `Replace` with `n == 0` or `old == new` gives `s`, the bounds of `Count`, `LastIndex` and `IndexByte`, the length of `Repeat`, no empty field in `Fields`, `TrimLeft(s, "/")` does not start with "/", and `ParseInt(FormatInt(i, b), b, 64)` gives `i` and a nil error.
- `examples/textmore` calls each one, with a contract for each function: 24 of the 31 proofs are `go_verify`, and 7 are a few lines by hand (constant strings for `ToUpper` and `ParseBool`, a may-panic call, the slash of `TrimLeft`, and the three base-0 and bad-base facts of `ParseUint` and `ParseInt`). `run-diff` compares the models with Go (textmore: 1280 calls, 0 differences). The new inputs of `run-diff` are base prefixes, `_`, the strings of `ParseBool`, "aa" (for matches that overlap), and U+212A and U+017F (runes that case folding takes to ASCII letters).
- Decided: `strings.EqualFold` is exact for two ASCII strings, and for other strings it compares the runes one by one with `foldRune`, an `opaque` function (two runes are equal under case folding if and only if they have the same `foldRune`). This is sound, and it is what Go does; the compiled model uses a guess (`foldRuneGuess`) that `run-diff` checks on the Latin-1 letters, U+212A and U+017F. The Unicode case tables are not in the model.
- Decided: `strings.ToUpper` is exact for ASCII and `opaque` (`toUpperText`) for other strings, as `strings.ToLower`. `strconv.Quote` is `quoteText`, the `opaque` function that the `strconv` errors already use.
- Decided: base 0 of `strconv.ParseUint` and `strconv.ParseInt` copies Go's steps: the prefix sets the base, the loop skips each `_`, a range error comes first, and then `underscoreOK` checks the underscores. The translator no longer rejects a base that is not a constant: a base that is not 0 or from 2 to 36 gives the error of Go, and `strconv.FormatInt` and `strconv.FormatUint` panic for it, as Go does.
- Decided: the precondition of `strings.Replace` and `strings.ReplaceAll` is one of three: the exact bound `(len(s) + 1) * (len(new) + 1) < 2^63`, both lengths less than 2^31, or a `new` that is not longer than a non-empty `old`. The last two are linear, so `omega` proves them from a contract such as `len(s) < 1000000`, and the last one does not need a bound on `s` (for example `ReplaceAll(s, " ", "-")` on the result of `ToLower`, whose length the model does not know). `strings.Repeat` has the same choice.
- Decided: `[]rune(s)` and `string(r)` are calls (`GoString.toRunesM`, `GoString.ofRuneM`) with specs, not pure functions, so that `go_verify` gets their lengths. `string(x)` for an integer that is not a rune is rejected, because it is almost always a bug (`go vet` warns).
- Not done: `strings.Builder` (a type with state; not in #41), the Unicode case tables for `ToUpper` and `EqualFold` of runes that are not ASCII, and the text of `strconv.Quote`.

### 8.15 Library models, tranche 4 (issue #42): sort, slices, maps and cmp

- New in the model: Lean models with proved specs of `sort.Strings`, `slices.Sort` (on each integer type and `string`), `slices.Contains`, `slices.Index`, `slices.Equal`, `slices.Clone`, `slices.Reverse`, `slices.Insert`, `slices.Delete`, `maps.Clone`, `maps.Copy`, `cmp.Compare` and `cmp.Or` (`lean/Go2Lean/Slices.lean`). `GoOrdered` is Go's `cmp.Ordered` for the types of the model: `<` is a strict total order on the integer types and on strings.
- The specs are strong enough for real contracts: `Sort` gives a sorted permutation; `Contains` is true if and only if an index has the value; `Index` gives the first index or -1; `Insert` and `Delete` give the length and each element; `maps.Copy` gives each entry; `Compare` gives -1, 0 or 1 with `<`; `Or` gives the first value that is not the zero value.
- The translator: a generic function can have the constraint `cmp.Ordered` (`[GoOrdered T]` in Lean), with `<` in the code and in contracts. Contracts can compare strings with `<`, `<=`, `>` and `>=`. A variadic model (`slices.Insert`, `cmp.Or`) takes the arguments of `...` as one slice.
- `examples/collections` calls each function, with a contract for each wrapper; 14 proofs are `go_verify`, the other 9 (`Max`, `Reverse`, `InsertAt`, `InsertAll`, `DeleteRange`, `Pad`, `Merge`, `NameOr`, `PortOr`) are a few lines by hand. `run-diff` compares the models with Go (collections: 840 calls, 0 differences).
- Decided: `slices.Clone` and `maps.Clone` are the identity in the model, because a slice and a map are values there; the copy of Go has its own memory, so a write to it cannot be seen through the old name (`CloneSet`).
- Decided: `sort.Strings`, `slices.Sort`, `slices.Reverse` and `maps.Copy` are in-out on their first argument, as `sort.Ints`.
- Decided: `slices.Insert` and `slices.Delete` follow the rules of append functions (`v = slices.Insert(v, …)`, or `return slices.Insert(p, …)` in an append function for `p`), and are rejected on other slice parameters, because Go moves the elements in the memory of the caller.
- Decided: a call of `slices.Insert`, `slices.Delete` or an append function counts as a write of a slice, so a function with one cannot have a slice expression. Without this, `b := a[0:1]; b = slices.Insert(b, 1, 9)` wrote `a[1]` in Go but not in the model; the same was true before for an append function of the package (`testdata/slicesshare`).
- Decided: the model of `slices.Delete` does not write zero values after the new length (Go 1.22 and later do), because with the rules above no code that the translator permits can read them. `TestDeleteZeroes` (`examples/collections`) shows them in Go.
- Decided: `slices.Sort` is a merge sort in the model. Go's sort is not stable, but the order is total, so the sorted permutation is unique and the two results are equal.
- Not done: the functions that take a function value (`slices.SortFunc`, `slices.IndexFunc`, `sort.Slice`, and others) stay with #45. `maps.Keys`, `maps.Values` and `slices.Collect` give iterators, which the model does not have. Floating-point types are not in the model, so `slices.Sort` on `[]float64` is rejected.

### 8.16 Library models, tranche 6 (issue #44): unicode/utf8, unicode, math/bits and path

- New: `std/` has copies of the Go source of `unicode/utf8`, `unicode` and `math/bits` (Go 1.27.4) with `//lean:` contracts. go2lean translates each one with the root `Go2Lean` (`lean/Go2Lean/Gen/`, proofs in `lean/Go2Lean/Proofs/`). A call of one of these packages from user code calls the translation, and the generated file imports `Go2Lean.Proofs.<Module>`, so the proof uses the proved contract (`libPackages` in `internal/translate/lib.go`). `examples/utf8` moved to `std/utf8`.
- `unicode`: `IsLetter`, `IsDigit`, `IsNumber`, `IsSpace`, `IsUpper`, `IsLower`, `IsPrint`, `ToUpper`, `ToLower` and `To`, with the tables that they use. `TestTables -update` writes `tables.go` from the tables of the standard library, and `TestSameAsStd` checks each function on each rune from -1 to `MaxRune + 1`. Proved: no panic, and each predicate and `ToUpper`/`ToLower` is exact for ASCII. The kernel checks the table facts (no stride is 0, each `CaseRange` has 3 deltas, the ASCII entries of `properties`).
- `math/bits`: all functions except `Div` and `Rem`, with the code unchanged. Proved: no panic and the ranges of the results. For the copy, the translator got shifts by a count of an unsigned type that is not a constant, and the library got lemmas for `uint16`, `uint32` and `uint64` (`lean/Go2Lean/Unsigned.lean`), `go_table` (the bounds of table entries), and `go_inst_int` and `go_inst_ne` (an instance of a `forall` of a contract at an index that the goal reads). `Slice.ofList` proves the length of a long literal with `decide +kernel`.
- `path`: Lean models with proved specs of `Join`, `Base`, `Clean`, `Dir`, `IsAbs`, `Split` and `Ext` (`lean/Go2Lean/Path.lean`). Contracts can call `path.Clean`, `path.Base`, `path.Dir`, `path.Ext` and `path.IsAbs`.
- `examples/stdcalls` calls each package, with a contract for each function; 6 proofs (the `path` calls) are a few lines by hand. `run-diff`: stdcalls 1400 calls (14000 with `-cases 400`), `std/unicode` 680, `std/bits` 1720, `std/utf8` 760, 0 differences. The strings of `run-diff` now have '/', ".", ".." and "//".
- Fixed on the way: `go/types` gives `len(a)` of an array as a constant, so the contract `len(cr.Delta) == 3` was `True`. Now a contract reads the size of the array in the model, where an array is a slice.
- Decided: `unicode/utf8`, `unicode` and `math/bits` are translations of copies of their source, not trusted models, because the translator handles their code (with small changes for `unicode`), and then the proofs trust only the translator.
- Decided: the copy of `unicode` has only the functions of the issue and `To`, with only the tables that they use, because the full `tables.go` (10000 lines) has scripts and categories that no function of the copy reads. A table is a `RangeTable` value and `lookupCaseRange` gives an index, because the translator has no pointers to package-level values.
- Decided: the tables of `unicode` are of one Unicode version, 17.0.0 (`tablesVersion`, from Go 1.27.4), and not of the Go that builds the program, because the Lean translation is fixed. With a Go of another Unicode version (go.mod permits Go 1.24, which has 15.0.0), `TestTables` is skipped and `TestSameAsStd` checks Latin-1 only.
- Decided: `is16` and `is32` require that no stride is 0, because Go's `%` panics on 0; the kernel checks this for each table.
- Decided: `path` has Lean models and not a translation, because `Clean` calls methods with a pointer receiver on a local value and `Join` is variadic and uses `make` with a capacity, which the translator does not support.
- Decided: the contracts of `math/bits` are ranges, not exact values (`OnesCount64` is less than 128, and `TrailingZeros16` has no upper bound), because exact values need facts about bit operations that `omega` cannot prove, and `bv_decide` adds an axiom. The Go test and `run-diff` compare the values.
- Decided: `Add32` requires a carry of 0 or 1, because the documentation of Go says so, and with a larger carry the carry out can be 2.
- Decided: `Go2Lean.lean` does not import the translations in `std/`; a generated file imports the ones that it calls, so a program that does not call `unicode` does not build its tables.
- Not done: the other functions of `unicode` (such as `IsPunct`, `IsGraphic`, `SimpleFold`), `Div` and `Rem` of `math/bits`, `path.Match`, and exact contracts for `math/bits` (such as `Len64(x)` is the number of bits of `x`).

### 8.17 Library models, tranche 5 (issue #43): bytes

- New in the model: Lean models with proved specs of `bytes.Equal`, `bytes.Compare`, `bytes.HasPrefix`, `bytes.HasSuffix`, `bytes.Contains`, `bytes.Index`, `bytes.LastIndex`, `bytes.IndexByte`, `bytes.Count`, `bytes.TrimSpace`, `bytes.TrimPrefix`, `bytes.TrimSuffix`, `bytes.Trim`, `bytes.TrimLeft`, `bytes.TrimRight`, `bytes.Split`, `bytes.Fields`, `bytes.Join`, `bytes.Repeat`, `bytes.ToLower`, `bytes.ToUpper` and `bytes.EqualFold` (`lean/Go2Lean/Bytes.lean`).
- `examples/textbytes` calls each one, with a contract for each function: 22 of the 26 proofs are `go_verify`, and 4 are a few lines by hand (the lengths of `TrimPrefix` and `TrimSuffix`, `Trim` with an empty cutset, and `Join` of a slice literal). `run-diff` compares the models with Go (textbytes: 1040 calls, 0 differences; 7800 calls with `-cases 300 -seed 7`). Two of three `[]byte` inputs of `run-diff` are now the bytes of a string input, so that the models get white space, separators and UTF-8.
- Decided: a `[]byte` is its bytes, as a string is, so each model is the model of the `strings` function with `Bytes.str` (`GoString.ofSlice`) on the arguments and `GoString.toSlice` on the result, and its spec comes from the spec of `strings`. One proof covers both, so the generic instances of #22 (`[T string | []byte]`) are not necessary for the models. `bytes.Equal` and `bytes.Compare` are new (`Bytes.cmpList`); `Compare(a, b) == -1` is proved to be `string(a) < string(b)`.
- Decided: in Go the results of `TrimSpace`, `TrimPrefix`, `TrimSuffix`, `Trim`, `TrimLeft`, `TrimRight`, `Split` and `Fields` share memory with the argument; the model gives a copy. So these calls have the rules of a slice expression `a[i:j]`: they are rejected in a function that writes a slice, and their results (also through a local variable, an element, or a `range` value) cannot be returned or put in a struct or a slice. A read-only use, such as `len(bytes.TrimSpace(p))` or `string(bytes.TrimSpace(p))`, is permitted. The same rule now applies to a local variable that holds `a[i:j]`, which the translator permitted before.
- Decided: a call of a `bytes` model can take the same slice two times (`bytes.Equal(a, a)`), because no `bytes` model writes an argument.
- Decided: a contract can call these `bytes` functions with `[]byte` arguments, as the `strings` functions.
- Not done: `bytes.Buffer` and `bytes.NewReader` (types with state, not in #43), `bytes.Cut`, `bytes.SplitN`, `bytes.Replace`, `bytes.ReplaceAll` and the other functions of `bytes`. Go gives a nil slice for some empty results (`TrimSpace` of white space); the model has no nil slice that is different from an empty slice.

### 8.18 Closures and function values (issue #45)

- New in the translator: a function type is a Lean function `A → GoM B`; a function literal is a Lean `fun` with the translation of its body (loops, `return` in a loop, `defer`); a variable or a parameter of a function type, a call of it, a named function as a value, a function that gives a function, and a function literal that is called at once (`internal/translate/closure.go`). A contract can call a function parameter (`f(x)`, `returns(f(x))`), and the proof stub of a function with function parameters has the hypothesis that `vcgen` needs for each call.
- New in the model: Lean models with proved specs of `sort.Slice`, `sort.SliceStable`, `slices.SortFunc`, `slices.SortStableFunc`, `sort.Search`, `slices.IndexFunc`, `slices.ContainsFunc` and `slices.DeleteFunc` (`lean/Go2Lean/Funcs.lean`). `examples/funcs` has 19 functions: 14 proofs are `go_verify`, and 5 (`Map`, `AddAll`, `FirstAtLeast`, `DoubleTwice`, `DoubleThenInc`) are a few lines by hand. `run-diff` compares the models with Go (funcs: 600 calls, 0 differences).
- Decided: a function literal has the *value* of the variables that it uses, at the time it is made, because Lean has no variable that two functions share. The translator rejects the cases where Go and the model can differ: a literal that changes a variable of the code around it, a variable that the code changes after the literal is made (later in the text, or in the same loop, which includes a recursive literal), a literal that writes a slice, map or pointer parameter or returns one that it did not make, and a literal that uses a loop variable in a module with Go before 1.22. The other choice, a model with a shared variable (a heap of mutable cells for the captured variables), would give proofs of programs with counters in closures, but it changes the model of every function that has a closure, and the models of the library functions would have to say which cells the function value writes. The check is part of the trust base (`docs/trust.md`), and the golden tests `closurereject` and `closures` cover it.
- Decided: a function value never writes its arguments, so the translator rejects a literal that writes a slice or pointer parameter, and a named function with in-out parameters as a value. A function value is a parameter, a result or a local variable, not an element of a slice, a map or a struct, because the model of those (`Inhabited`, `DecidableEq`) would need a function value to have a default and an equality.
- Decided: in a contract, `f(x)` for a function parameter `f` is `GoM.valueD (f x) 0`: the value that the call returns, or the zero value if it panics. `returns(f(x))` is `GoM.Returns (f x)`: the call does not panic. A function that calls `f` needs `returns(f(y))` in its precondition for the proof of "does not panic", and a contract can state what `f(y)` is. The other choices were to make each function value total (a precondition that the caller must prove, whether the function calls it or not) and to give each function parameter its own contract (a spec of `f`, as in a Dafny `ensures` of a delegate). The first is too strong for a function that calls `f` only for some arguments, and the second needs a second contract language. With `returns`, the contract states the weakest fact that the proof needs. The proof stub has `have h_f := fun a => GoM.triple_returns (f a)`, a hypothesis that `vcgen` uses as the spec of each call of `f` (a local hypothesis of the form `∀ a, ⦃ … ⦄ f a ⦃ … ⦄`); `go_fn_inst` instantiates `∀ y : Int` facts at the integer arguments of the calls, and `go_subst_toInt` makes `go_verify` work on the call results that `vcgen` names.
- Decided: `sort.Slice` and `sort.SliceStable` are translated with a function of two elements. Go gives `less` two indexes, and `less` reads the slice, which the sort changes. The translator permits only a `less` that is a function literal in the call and reads the slice as `a[i]` and `a[j]` and uses `i` and `j` for nothing else; then `less(i, j)` is a function of the two elements, and the model gives it the elements. A `less` that reads another slice at `i` (`w[i] < w[j]`) is a function of the positions, and the model cannot give it the elements, so it is rejected.
- Decided: the sort models are a merge sort (`List.mergeSort`, stable), with a spec in terms of `IsSWO`, a strict weak order (asymmetric, and "not less" is transitive): a permutation, and sorted if `less` is a strict weak order. The stable sorts also have the stability (`List.pair_sublist_mergeSort`). The unstable sorts of Go (`sort.Slice`, `slices.SortFunc`) have the same spec without the stability, because Go's pdqsort can put equal elements in any order; for at most 12 elements Go uses insertion sort, which is stable, so `run-diff` agrees. Go does not promise this either way, and for more elements with equal elements the result of Go and the model can differ. The model calls `less` on each pair of elements; its spec needs `(less x y).Returns` on each pair, which is sufficient, because Go calls `less` on some pairs of the elements of the slice.
- Decided: `sort.Search` is the loop of Go with its probes (`searchAux`), so the result is the same for each `f`, also for one that is not false and then true, and the spec has "false and then true" as an assumption. The probes use the mathematical integers; they equal the `uint` computation of Go for 0 ≤ i < j < 2^63.
- Decided: `slices.DeleteFunc` follows the rules of `slices.Delete`: `v = slices.DeleteFunc(v, f)` with a local variable, because Go moves the elements in the memory of its argument (and writes zero values after the new length in Go 1.22 and later).
- Decided: `slices.IndexFunc` and `slices.ContainsFunc` stop at the first true value, and their spec needs that the function returns for each element (a stronger precondition than Go needs: Go does not call the function after the first true value).
- Not done in this section (8.21 does the `strings` functions and `sort.Sort`): a function literal that changes a variable of the code around it is not supported: a model with a shared variable would be needed. A function that is a result has no contract, so a proof cannot use what `Adder(3)(x)` computes.

### 8.19 Library models, tranche 2, part 2 (issue #40): pointer error types and errors of the standard library

- New in the model: `Err.val` has a `ptr` flag, so a `*T` as an `error` is a different error from a `T` (`toErrPtr`, `errorsAsF`, `Std.errorsAsPtr` in `lean/Go2Lean/Errors.lean`). `strconv.NumError` is a Lean structure (`Func`, `Num`, `Err`) with an `ErrType` instance, and the error of each `strconv` function that parses is a `*strconv.NumError`. The sentinels `io.EOF`, `io.ErrUnexpectedEOF`, `io.ErrShortWrite`, `io.ErrShortBuffer`, `io.ErrNoProgress`, `io.ErrClosedPipe`, and `fs.ErrInvalid`, `fs.ErrPermission`, `fs.ErrExist`, `fs.ErrNotExist`, `fs.ErrClosed` (with the same variables of `os`) have a Lean definition with an identity.
- New in the translator: an error type can have its `Error` and `Unwrap` methods on a pointer receiver. `&T{…}` is an `error`. `errors.As` takes a target `var pe *T` or `var ne *strconv.NumError`. The translator rejects the other conversions and the unsafe uses of the target (see `testdata/errorsptr`).
- `examples/errs` has 56 functions and methods now: the pointer forms (`PtrCode`, `PtrWrapped`, `PtrNested`, `PtrOuter`, `PtrJoined`, `PtrIsNotValue`, `ValueIsNotPtr`), `io.EOF` and `os.ErrNotExist` (`IsEOF`, `IsEOFExact`, `EOFWrapped`, `ReadErr`, `IsMissing`, `MissingWrapped`), `*strconv.NumError` (`NumErrFunc`, `NumErrNum`, `NumErrIsSyntax`, `NumErrWrapped`), and `Build` and `Classify`, which make an error of 14 kinds from an integer so that `run-diff` reaches each one. Each proof is `go_verify` or a few lines by hand. `TestStdSentinels` and `TestNumErrorText` compare the texts and identities of the models with Go.
- Decided: a pointer in the model is a value with one owner, so `Err.val` keeps the value and a flag. This is exact for a `*T` as an `error` because the translator permits only `&T{…}` (a new pointer, never nil), so no other name for the value exists.
- Decided: `errors.As` with a target `*T` gives a copy of the value that the error holds. The translator permits only the uses of the target that cannot tell the difference from a pointer to the same value: `pe == nil`, `pe != nil`, field reads, calls of methods that do not write the receiver, and an assignment to `pe`. A write through `pe` and a copy of `pe` are rejected.
- Decided: a `*T` as an `error` that is a variable or a call result is rejected: a variable is a second name for the value, and a nil `*T` in an `error` is not a nil `error`, which the model cannot show.
- Decided: `os.ErrNotExist` and `fs.ErrNotExist` have one identity (`io/fs.ErrNotExist`), because they are one variable in Go.
- Decided: the `Error` and `Unwrap` methods of an error type must not write their receiver; with a pointer receiver, the contract needs `//lean:requires e != nil`. The `ErrType` instance calls them with `some x`.
- Decided: `*strconv.NumError` has no methods in code: `ne.Func`, `ne.Num` and `ne.Err` are fields, and `err.Error()` gives the text.
- Not done (stays with #40): error types of other packages (`*os.PathError`, `*fs.PathError`), `errors.As` with a target of an interface type, a target of `errors.Is` that is not a sentinel, and error types with `Is`, `As` or `Unwrap() []error` methods.

### 8.20 go2lean needs (issue #46)

- New: `go2lean needs ./...` lists each call of a library function that has no model, and each unsupported construct, in the code that the contracts reach (the code that `check` translates). It does not stop at the first error. It groups the calls by function, puts the function with the most calls first, and gives the open issue (`modelIssues`) or the links to search for an issue and open one. `-all` looks at all the code of the packages, with or without contracts. `-json` prints JSON. Other errors (for example, in a contract) and the packages that go2lean could not read are in their own sections.
- On a copy of `github.com/blang/semver/v4` with `-all`: 9 functions with no model at 47 places (`fmt.Printf` 24, `fmt.Println` 8, `strconv.AppendUint` 6, `strings.ContainsAny` 2, …), and 21 unsupported constructs at 66 places.
- Decided: the translator records the kind (`NoModel` or `Unsupported`), the name and the issue in each `translate.Error`, where it makes the message, and `needs` reads them. So there is no second list of the functions that have a model.
- Decided: `needs` is a translation of each package with all the errors kept (`translate.Needs`). `-all` sets `Options.All`, which makes the scope strict, as for a package with no contracts.
- Decided: a call of a package of another module is not in the list, because the translator translates that package too (`isDep`); its own calls are in the list when `needs` looks at it.
- Decided: `needs` exits with 0 when it lists missing models, because the list is its result; it exits with 1 only when a package cannot be read. The text shows 5 positions for each item, and the JSON shows all.
- Decided: an unsupported construct is grouped by its message (such as `channels`), so a message with a type name (`type Range`) is its own group.
- Not done: a construct inside a construct that is unsupported (for example, a call in the body of a function literal) is not in the list, because the translator does not translate that body.

### 8.21 The rest of closures: `strings` functions and `sort.Sort` (issue #45)

- New in the model: `lean/Go2Lean/StringsFunc.lean` has `strings.IndexFunc`, `LastIndexFunc`, `TrimLeftFunc`, `TrimRightFunc`, `TrimFunc`, `Map` and `FieldsFunc` over the runes of a string (`GoString.runesFrom`, the runes that `range` reads; `Strings.lastRunesFrom`, the runes that `utf8.DecodeLastRuneInString` reads from the end). Each spec is proved with `∀ c, (f c).Returns` as a hypothesis. `examples/strfuncs` has 13 functions with proofs (`go_verify`, and one `vcgen` for the mapping function of `strings.Map`); `run-diff` compares the models with Go, also for strings that are not valid UTF-8 (strfuncs: 480 calls, 0 differences).
- New in the translator: `sort.Sort(T(x))` and `sort.Stable(T(x))` for a named slice type `T` with `Len`, `Less` and `Swap` in the standard form (`internal/translate/sorttype.go`). The type and its methods are not translated: the call is the model of `sort.Slice` or `sort.SliceStable` with the `Less` method as the less function. A quantifier in a contract can have the type `rune` (and the other integer types), so that a contract can call a function of a rune.
- Decided: `sort.Sort` takes only the form with a named slice type. go2lean has no named type that is not a struct, and `sort.Interface` is an interface of another package, so the general case (a struct, a pointer receiver, `sort.Reverse`, `sort.IntSlice`) would need named slice types and interfaces of other packages. The common code is `type ByAge []Person` with the three methods, and the translator checks that `Len` is `return len(a)` and `Swap` swaps two elements, so the sort is a sort of the elements. Another choice was to translate named slice types and their methods: more code, and each type would need its own proofs of the shared-memory rules. The type and its methods are left out of the Lean file, and any other use of the type is an error (`sortreject`).
- Decided: the specs of the `strings` functions need `∀ c, (f c).Returns` for all runes, not only for the runes of `s`. A contract is easier to write (`forall c rune :: returns(f(c))`), and `TrimRightFunc` and `LastIndexFunc` read the runes from the end, which can be different from the runes of `range` for a string that is not valid UTF-8; a fact about all runes holds for both.
- Decided: `strings.Map` and the `Trim` functions are as in Go for a string that is not valid UTF-8: each byte that is not valid is U+FFFD (one byte wide when read from the start), and a mapping that gives the same rune gives its encoding (3 bytes for U+FFFD). `strings.Map` panics in the model if the result has 2^63 bytes or more (Go runs out of memory), and its spec needs `4 * len(s) < 2^63`.
- Decided: the specs say where the result is in the string, and what the function gives at the edge of the part that is removed, not the whole result as a function of the runes: `TrimLeftFunc` gives `s[k:]` where `k` is the index of the first rune where the function is false; `TrimRightFunc` gives `s[:k]`; `TrimFunc` gives `a + r + b`. The result of `FieldsFunc` has no empty field, and each field is a part of the string (`<:+:`).
- Not done (stays with #45): a function literal that changes a variable of the code around it (a model with a shared variable is needed, as in 8.18); function values as elements of slices, maps and structs (the model of those needs a default and an equality for a function value); a contract on a function that is a result (`Adder(3)(x)`); `strings.ContainsFunc`, `bytes.IndexFunc` and the other `bytes` functions with a function; `sort.Sort` of `sort.Reverse(…)`, `sort.IntSlice`, `sort.StringSlice` and of a struct that implements `sort.Interface`.

## 9. Risks


| Risk | Answer |
|---|---|
| The model of Go semantics is incorrect. | Differential tests from M3. Small, readable Lean library. Each semantic rule cites the Go specification. |
| Proofs are too much work for normal Go programmers. | Strong default tactic. Bounded check before proof. Proof files are a good task for an AI agent, and Lean checks the result. |
| Aliasing makes stage C proofs very long. | Value semantics where the tool can show there is no aliasing. Separation logic only as a last step. |
| Lean versions change `Std.WP` and `vcgen`. They are experimental in Lean 4.36, and `Std.Do` was deprecated in the same release. | Pin the toolchain in `lean-toolchain`. Update on a schedule. Keep the encoding in the `Go2Lean` library, so that the translator does not change when the proof engine changes. |
| The Go subset is too small to be useful. | Select the examples from real code first, and let them set the order of features. |

## 10. Open items for Alex

1. Done: Lean 4.36.0 is installed with `elan` (Homebrew `elan-init`).
2. Order of work. This plan does sequential code first (M1 to M5) and concurrency after that (M6, M7). If the TLA+ part is the primary interest, M6 can come directly after M2.
3. Target code. A real Go package that you want to verify would set the feature order better than textbook examples.
4. Decided by Alex on 2026-12-07: the repository is public, with the MIT licence. Alex changes the visibility in the GitHub settings.

### 8.22 Build constraints and crashes in go2lean needs (issue #58)

- Fixed: `needs`, `gen` and `check` read all `.go` files of a package, so a file for another platform or build tag gave "redeclared" and "expected package" errors, and `needs -all` gave no result for 6 of 40 modules. They now read only the files that `go build` uses (`translate.GoFiles`, with `go/build`): not the test files, and not the files that a `//go:build` line or a `_GOOS`/`_GOARCH` file name excludes.
- Decided: use `go/build` with the current GOOS, GOARCH and the default tags, and not `go/packages`. The translator already reads the files itself, and `go/build` is in the standard library.
- Decided: cgo is off (`CgoEnabled = false`), so a file that has `import "C"` is not read, and a file with `//go:build !cgo` is. go/types cannot check `import "C"` from source.
- Decided: a package with no file that `go build` uses gives the error `no Go files`. `needs` skips such a package, when it looks for the packages to read.
- Fixed: a call of a method of a type with no name (for example an interface literal), and a function literal in the value of a package variable, were crashes. They are now unsupported constructs.
- Decided: a panic in the translation of one declaration is an error of kind `internal`, with the position of the declaration, and the translation goes on. A panic outside a declaration is an error for the package, with the position of the last declaration. So one bad package does not stop `needs` for the others.

### 8.23 Language constructs: `make` with a capacity, named types, nil, `any` and type assertions (issue #61)

- New in the model: `Slice.makeCap` (`make([]T, n, c)`: panics if `n` is negative or `c` is less than `n`, then `Slice.make n`), with a proved spec; `Err.asType_toErr` and `Err.asType_toErrPtr` (a type assertion on an `error` finds the value that was made an `error`); `conv_int64_uint8`; `GoMap.ofList_nil`. The translator makes `GoAny` for a package that uses `any` (`internal/translate/dyn.go`).
- New in the translator: named types that are not structs (an `abbrev`, with methods `T.M`, conversions and constants), `nil` for each type that can be nil, `any` values, and `x.(T)`, `v, ok := x.(T)` and `switch v := x.(type)` on `any` and on `error`. `sort.Sort(T(x))` now also translates the type `T` and its three methods, as any named type (the special rule that left them out is gone).
- `examples/lang` has 46 functions and methods with contracts and proofs (`go_verify`, a few by hand), a Go test, and a run in `run-diff` (1680 calls, no difference). The harness makes inputs of a named type and of `any` (nil, an error, or a value of each case of `GoAny`).
- Survey, `go2lean needs -all` on 8 modules (`blang/semver`, `google/uuid`, `spf13/pflag`, `spf13/cobra`, `pelletier/go-toml`, `gorilla/mux`, `mitchellh/mapstructure`, `fatih/color`), before (87380bc) and after, places of the construct: `nil` of a type other than a pointer, slice, map or error 440 (7 modules) → 2 (2 modules); named type declarations 63 (8 modules) → 19 (6 modules); methods on named types 101 (6) → 11 (3); `make` with a capacity 34 (6) → 0; type assertions and type switches on interfaces of other packages, and `any` in them, 135 (7) → 100 (7), most of them now for types that `GoAny` has no case for (slices, maps, pointers, `[]byte`); `any` values 32 (4) → 95 (5), for the same reason; package-level variables that change 64 → 64. New, and a more exact reason than before: `== nil` on a slice or a function value, 63 (7 modules). All unsupported places: 4476 → 3433.
- Decided: a named type that is not a struct is a Lean `abbrev` of its underlying type, not a new structure. It has the operations, the comparisons, the instances and the proofs of its underlying type, and a conversion is the same value. The cost: Lean cannot tell `Kind` from `uint8`, so the translator, which has the Go types, does. `any` has a case for each type, so `any(Red)` and `any(uint8(0))` differ.
- Decided: the name of a method of a named type that starts with a lower case letter has a prime in Lean (`IDs.get'`), because `ids.get i` in the generated code would otherwise be the method of the user.
- Decided: a field that has the name of a type of the package, in a struct (`ID ID; Parent ID`), makes Lean read a later `ID` as the field. A type in such a struct has its namespace in the name (`typeRef`).
- Decided: `make([]T, n, c)` checks the arguments as Go does and ignores `c`. `cap(s)` stays unsupported. Go also panics, or runs out of memory, for a very large `n`; as for `make([]T, n)`, the model does not, so the example takes `int8` and `uint8`.
- Decided: a nil slice is an empty slice in the model, so `return nil` and `var s []T` are fine, but `s == nil` is an error (an empty slice that is not nil gives another result in Go). A nil function value is a function that panics when it is called, as in Go, and `f == nil` is an error: a Lean function has no equality. The alternative, to make a function value an `Option`, would change each model that takes a function. Both errors name #61.
- Decided: `any` is a closed sum type for the package (`GoAny`), as an interface of the package is, with a case for each basic type (`int` and `int64` are two cases), struct type, named type and an error, and nil. Another choice was an open type with a type tag and a value in a universe: it would need an equality of types and a cast for each assertion. A value of an error type of the package is an `err` in an `any`, as it is in an `error`, because its `ErrType` instance comes after `GoAny` in the file and so `GoAny` cannot name it; `x.(error)` and `x.(MyErr)` then agree.
- Decided: a type assertion or a case of a type switch is a probe, an `Option` of the value (`match x with | .T v => some v | _ => none`, or `Err.asType`), so one case can be a type that `GoAny` has no case for only as an error. A type switch is an `if let` chain, in the order of the cases; a case with more than one type gives the value of the type of the subject. A type assertion on an `error` does not unwrap: `errors.As` is the call that walks the chain.
- Decided: `any` and an interface of the package cannot be a field of a struct or a part of a named type: the sum types have a case for each struct, so the struct would be a part of itself, and Lean has no mutual structures. It is an error, with its own reason. A slice or a map of `any` as a parameter or a result is fine.
- Decided: `sort.Sort(T(x))` keeps its rule (`Len`, `Swap` and `Less` in the standard form) but the type and its methods are translated, so code can use them: the work was only to take away the special case, and the proofs of the methods are in `examples/funcs`, with `//lean:requires` for the indexes.
- Decided: a type switch that has a `default` and where each case ends with a `return` is a terminating statement, as in the Go specification, so the model has no `throw` after it (Lean gave a warning for dead code).
- Decided: the proofs of `RoundTrip` and `CodeThroughAny` in `examples/lang` have the type assertion in the function and do not call `CodeOf`: a call uses the proved contract of the callee, which cannot say that the error is a `CodeErr`.
- Not done (stays with #61): package-level variables that a function changes (the model has no shared state); `s == nil` for a slice and `f == nil` for a function value; `nil` for a channel (channels are only in `//lean:system` functions).
- Not done (not in an issue): pointers, slices, maps and functions in an `any` (`[]any` and `map[string]any` as parameters are fine, but a `[]byte` or a `map[string]any` held in an `any` is not); assertions to an interface (`x.(fmt.Stringer)`); `==` of two `any` values; generic named types; named types of a function, a pointer or a channel; a named type that is not a struct as an error type (`type MyErr string`); an `any` or an interface of the package in a struct.

### 8.24 Library models, tranche 7 (issue #59): input, output, exit and mutexes

- New in the model (`lean/Go2Lean/Sys.lean`, each with a proved `@[spec]`): `fmt.Print`, `Println`, `Printf`, `Fprint`, `Fprintln`, `Fprintf`, `log.Print`, `Println`, `Printf`, `log.Fatal`, `Fatalf`, `Fatalln`, `os.Exit`, `os.Getenv`, `w.Write`, `io.Copy`, `flag.Parse`, `flag.String`, `flag.Int`, `flag.Bool`, `time.Now`, and `Lock`, `Unlock`, `RLock`, `RUnlock` of `sync.Mutex` and `sync.RWMutex`. The types are `Writer`, `Reader`, `File` (`os.Stdin`, `os.Stdout`, `os.Stderr`), `Time`, `Mutex` and `RWMutex`. `GoError` has a new case, `exit`.
- New in the translator (`internal/translate/sys.go`): the calls, `os.Stdout` and the other variables of `os`, the types, a conversion of `*os.File` to `io.Writer` and `io.Reader` (`valueAs`), `_, _ = call`, a package-level `var mu sync.Mutex` with no value, and `defer mu.Unlock()`.
- `examples/iosync` has 14 functions and methods with contracts and proofs (`go_verify`, no proof by hand), a Go test, and a run in `run-diff`. Golden tests: `sysmodels` (the output) and `sysreject` (each rejection).
- Survey, `go2lean needs -all ./...` on 4 modules, before (8f0c377) and after, library functions with no model (places): `spf13/cobra` 39 (153) → 28 (97); `sirupsen/logrus` 73 (115) → 64 (99); `fatih/color` 7 (13) → 2 (3); `Masterminds/semver` 11 (18) → 10 (15). Unsupported constructs (places): cobra 96 (577) → 96 (546), logrus 90 (505) → 88 (494), color 15 (136) → 18 (135), semver 16 (66) → 17 (69). The unsupported constructs go up in two modules because the code that the calls reached is now translated, and it uses the results of `fmt.Fprintf`, or an `*os.File` comparison, which have their own reasons.
- Decided: output is not recorded. A model that writes does nothing: GoM has no state, and a proof does not depend on the text. The alternative, an output log in the monad, would change each model and each proof, for a property that no contract of the examples says.
- Decided: the results of a function that writes are not available (`n, err := fmt.Fprintf(…)` is an error); `_, _ = …` and a statement are fine. A model with `err = nil` would be wrong, because a write can fail, and an opaque error would need a value that each call makes new.
- Decided: `os.Exit` and `log.Fatal` are `GoError.exit` (a new case, not a `panic`), and `//lean:may_panic` permits them. No new keyword `//lean:may_exit`: the contract is the same (the postcondition holds if the function returns), and a second keyword would need a second error postcondition. The case `exit` is separate so that a later `recover` can catch a panic and not an exit, as in Go.
- Decided: `sync.Mutex` and `sync.RWMutex` are values with no state, and `Lock`, `Unlock`, `RLock` and `RUnlock` do nothing, outside `//lean:system`. The other choice, a flag in the mutex and a failure for a second `Lock`, needs a method with a pointer receiver on a field (`c.mu.Lock()`), which the model of pointers cannot write (a pointer has one owner, and a field has no pointer). The cost is in `docs/trust.md`: a proof does not find a deadlock; `//lean:system` does. An embedded mutex, `TryLock` and `sync.Once.Do` are errors.
- Decided: `sync.Once.Do` is not modelled (an error that points to #45, because it takes a function). A no-op would be wrong (the function must run once), and "run the function" would be wrong the second time; it needs the state of the `Once`, as the mutex does.
- Decided: `os.Getenv`, `flag.String`, `flag.Int` and `flag.Bool` are `opaque` functions of the key or name, so the same name gives the same value. This is true if nothing changes the environment, and there is no model of `os.Setenv`. `time.Now()` is a value of an opaque type with no operation, so the model does not need a new value for each call: no proof can tell two apart. `time.Since`, `Sub` and `==` need a model of `Duration`, and stay for later.
- Decided: `io.Writer` and `io.Reader` are opaque, and a value comes only from a parameter or from `os.Stdout`, `os.Stderr` or `os.Stdin`. A `bytes.Buffer` or a type of the package with a `Write` method as a writer is an error, because its `Write` method would change the program in Go and not in the model.
- Decided: an argument of a function that writes can be of any type that the translator knows (`fmtOpaque`); it is evaluated, because it can panic. `args...` is one opaque argument.
- Not done (stays with #59): `os.Open` and `os.Create` (file contents and errors are inputs; they need an opaque error and `*os.File` values that are not the standard streams), `sync.Once.Do`, `time.Since` and the methods of `time.Time`, the other functions of `flag`, `os` and `log` (`flag.Args`, `log.SetFlags`, `log.New`). `strconv.ParseFloat` and `math.IsNaN` stay with #60 (floats).

### 8.25 Library models, tranche 8 (issue #60): types with state

- New in the model: `lean/Go2Lean/State.lean` (`Builder`, `Buffer`; `WriteString`, `WriteByte`, `WriteRune`, `Write`, `Reset`, `Grow`, `String`, `Len`, `Bytes`, `bytes.NewBufferString`, and `fmt.Fprint*` on them, each with a proved `@[spec]` and a `P` variant for a pointer), `Float.lean` (`floatToInt`, `math.Abs`, `Floor`, `Ceil`, `Sqrt`, `IsNaN`, `IsInf`, `Inf`, `NaN`, `strconv.FormatFloat`, `strconv.ParseFloat`) and `Time.lean` (`Duration`; the methods `Nanoseconds`, `Microseconds`, `Milliseconds`, `Seconds`, `Minutes`, `Hours`, `Abs`, `Truncate`, `String`; `Time` with `Add`, `Sub`, `Before`, `After`, `Equal`, `IsZero`, `Unix`, `UnixMilli`, `UnixNano`, `time.Unix`, `Since`, `Until`, `Sleep`). `Time` in `Sys.lean` has a field now.
- New in the translator: `internal/translate/state.go` (the calls of buffers and builders are in-out calls through `inoutArgs`, `findInOut`, `findMutable` and `callWithWriteBack`; `Bytes()` has the alias rules of a slice expression; a copy of a buffer is an error), floats in `types.go`, `expr.go`, `fmt.go` and `spec.go` (types, zero values, constants as `Float.ofBits`, operations, comparisons, conversions; a float in a contract is an error), and `time` in `sys.go`. `internal/diff` makes float inputs and prints float results by their bits, qualifies the names of other packages (`time.Duration`) and prints a named type by its underlying type.
- Examples (`go_verify`, no proof by hand): `examples/state` (12 functions and methods), `examples/floats` (15), `examples/floatstr` (3, not in `run-diff`) and `examples/clock` (21), each with a Go test; `run-diff` on `state` 280 calls, `floats` 600 and `clock` 600, no difference. Found by `run-diff`: `Grow` of a very large number panics in Go. Golden tests: `statemodels`, `statereject`, `floatmodels`, `floatreject`, `timemodels` and `timereject`.
- Survey, `go2lean needs -all ./...`, before (e409e74) and after, library functions with no model (places) and unsupported constructs (places): `dustin/go-humanize` 33 (68) → 23 (45) and 24 (198) → 13 (68); `olekukonko/tablewriter` 71 (320) → 61 (145) and 183 (1217) → 173 (1066); `spf13/cobra` 28 (97) → 20 (55) and 95 (544) → 91 (504); `tidwall/gjson` 9 (28) → 4 (4) and 76 (289) → 70 (254).
- Decided: a `strings.Builder` and a `bytes.Buffer` are values (a `Slice UInt8` of the bytes) and a method that writes gives the new value after its results, so they use the existing in-out calls (`callWithWriteBack`) and the rules for pointers with one owner: `var b strings.Builder`, `&bytes.Buffer{}`, `new(bytes.Buffer)`, a pointer parameter and a field. A call that writes is a statement or the value of an assignment, not a part of an expression. The alternative, an `Option Buffer` for each buffer and a new owner for `&b`, would have made each local buffer a pointer.
- Decided: `fmt.Fprint`, `Fprintln` and `Fprintf` with a buffer as the writer append `sprintfText` (and `sprintText`, `sprintlnText`), the text of `fmt.Sprintf`: the model does not know it, so a proof knows the old bytes come first. This is sound because the same arguments give the same text in Go. `&b` or a buffer as an `io.Writer` anywhere else is an error, because the effect of `w.Write` on the buffer would be lost (the model of `io.Writer` is opaque). These print models do not panic at 2^63 bytes: a proof cannot show that an opaque text is short, and no machine has 2^63 bytes.
- Decided: `Bytes()` gives a copy in the model. It has the rules of a slice expression (an error in a function that writes a slice; a buffer write counts), and a return of `b.Bytes()` of a local buffer is permitted, because nothing can write the buffer after the return.
- Decided: a copy of a `strings.Builder` or `bytes.Buffer` value is an error (Go panics at the next write of a copied builder, and a copied buffer shares its bytes). `Grow(n)` panics for `n` of 1 TiB or more: `run-diff` showed that Go panics for a very large `n`.
- Decided: `float64` is the Lean `Float` and `float32` is `Float32`, with all values opaque in proofs and computed by the machine in the compiled model, not a model of IEEE 754 in Lean. A real model in Lean would be a large proof of rounding for each operation; `Float` is already the machine's double, and `run-diff` checks it against Go bit for bit (600 calls). So a proof about floats shows no panic and the results that are not floats; the cost is that a contract cannot say anything about a float value or order. A float in a contract is an error (Lean's `=` on `Float` is not `==`).
- Decided: float comparisons are `==` and `!=` as `Float.beq` (a `Bool`), and `<`, `<=` as the decidable propositions of `Float`, so NaN behaves as in Go. A struct, an array or a type argument with a float is not comparable (no `DecidableEq`; NaN), a map with float keys, the sorts of floats and `cmp` and `slices` functions on floats are errors, and so is a float to `uint64`. A float to a smaller integer type is the `amd64` value of the conversion to `int64`, truncated (Go says the value depends on the machine). In the survey, `ParseFloat` and `FormatFloat` were the most used float functions.
- Decided: `strconv.ParseFloat` gives an `opaque` value and an `opaque` error of the string and the bit size, and `FormatFloat` an `opaque` text, as `Getenv` does. A model of the syntax of Go (hexadecimal floats, underscores, `inf`, `nan`) with a correct rounding is a large job for a function whose result the proof would not use, so `examples/floatstr` is not in `run-diff`.
- Decided: `time.Duration` is `abbrev Duration := Int64` (the constants and the arithmetic of `int64`, with wrap-around as in Go), and a `time.Time` is a count of nanoseconds since the epoch in a structure, with no location and no monotonic clock reading. `Sub` stays at the limits of `Duration` as Go does, and `time.Unix` panics beyond 2^62 seconds, where `Add` stays at the limit: a contract cannot name a `Time`, so a panic in `Add` would make each use on a parameter unprovable. `==` on a `Time` (or on a struct with one) is an error. The spec of `time.Now()` says nothing, so a proof cannot relate two calls: this is why the instants can have a value now.
- Not done (stays with #60): `io.Reader` as an interface with `*bytes.Buffer` and `*strings.Reader` (the read methods of a buffer need a read offset in the model, `bytes.NewBuffer` takes a slice that it then owns, and `Reader` is opaque); the other `math` functions (`Pow`, `Log`, `Max`, `Min`, `Trunc`, `Round`), `time.Date`, `Format`, `Parse` and `Round`; the harness of `run-diff` does not make inputs of `*strings.Builder` and `*bytes.Buffer` or of `time.Time`, so the functions that take them are skipped.

### 8.26 Library models, tranche 9 (issue #70): sync/atomic, sync.Map, net/url and regexp

- New in the model: `lean/Go2Lean/Sync.lean` (`Std.atomicLoad`, `atomicStore`, `atomicAdd`, `atomicSwap`, `atomicCompareAndSwap`; `SyncKey`, `SyncMap`, `Std.syncMapLoad`, `syncMapStore`, `syncMapLoadOrStore`, `syncMapLoadAndDelete`, `syncMapDelete`), `Url.lean` (`URL`, `Userinfo`, a port of `net/url` of Go 1.24: `Std.urlParse`, `urlString`, `urlHostname`, `urlPort`, `urlEscapedPath`, `urlIsAbs`, the escape and unescape functions, `urlUser`, `urlUserPassword`, `urlUsername`, `urlPassword`, `urlUserinfoString`) and `Regexp.lean` (`Regexp`, the syntax tree `Re`, a parser and a backtracking matcher, `Std.regexpCompile`, `regexpMustCompile`, `regexpMatchStringPat`, `regexpQuoteMeta` and the methods `regexpMatchString`, `regexpFindString`, `regexpFindStringIndex`, `regexpFindStringSubmatch`, `regexpFindStringSubmatchIndex`, `regexpFindAllString`, `regexpReplaceAllString`, `regexpReplaceAllLiteralString`, `regexpNumSubexp`, `regexpString`). Each function has a proved `@[spec]`.
- New in the translator: the types in `sys.go` (`sysType`), the calls of `url` and `regexp` in `sysCall`, the zero values (`syncZero`), the atomic and `sync.Map` operations as `stateOp` in `state.go` (the calls that change the value are in-out calls, as the methods of `strings.Builder` are, and `atomic.AddInt64(&x, d)` is the same call with the operand of `&` as the value), the key of `sync.Map` (`syncKey`), `c.Load()` in a contract (`spec.go`), the check of a constant regexp pattern (`regexp.go`), and the error messages for the forms that are not modelled (`missing.go`).
- Examples (`go_verify`; `Version` has one proof by hand for `MustCompile` of a constant pattern, with `decide +kernel`): `examples/syncs` (16 functions and methods), `examples/urls` (18) and `examples/regexps` (21 functions; `Battery` runs 26 patterns on 10 fixed texts and on its argument), each with a Go test and a run in `run-diff`. `run-diff` found no difference on 7200 calls of `urls` for each of 3 seeds (Go 1.27.4) and on 525 to 840 calls of `regexps` for each of 8 seeds (`GOTOOLCHAIN=go1.24.0`, the version of CI). It found one difference in the first `regexps` model: an iteration of `(a*)*` that matches the empty text must end its thread (see `docs/trust.md`). A deliberate defect (the order of the two sides of `|` swapped) gave 10 differences, so the test sees the rules of priority. Golden tests: `syncmodels` and `syncreject`.
- Survey, `go2lean needs -all ./...`, before (c9bef62) and after, library functions with no model (places) and unsupported constructs (places): `spf13/cobra` 20 (55) → 19 (54) and 91 (500) → 91 (504); `go-chi/chi` 50 (175) → 48 (172) and 116 (723) → 116 (721); `gorilla/mux` 20 (44) → 10 (21) and 53 (259) → 51 (230); `Masterminds/semver` 7 (10) → 4 (4) and 15 (64) → 15 (64). The constructs of cobra go up by 4 places because the code that the calls reached is now translated.
- Decided: `atomic.Int64` and the other atomic types have the Lean type of their value (`Int64`, `Int32`, `UInt64`, `UInt32`, `Bool`), and their methods are in-out calls (as `strings.Builder`). With one goroutine an atomic operation is a plain operation, so no structure is needed, and `Add` is the `+` of the type (with wrap-around, as in Go). The other choice, a structure with a field, would need a projection for each use and a new proof of each lemma about integers. The cost is in `docs/trust.md`: a proof says nothing about two goroutines.
- Decided: the functions `atomic.AddInt64(&x, d)` and the like are the same models, with `&x` (a variable or a field) as the value that changes. A pointer variable (`atomic.AddInt64(p, 1)`) and a `*atomic.Int64` are errors: they need a pointer to a number or an alias for an int, which the model of pointers (one owner, no pointer to a field) does not have. This is a language feature, so it stays with #61.
- Decided: `sync.Map` is a `GoMap SyncKey GoAny` with a proof that it is not nil. The key has a basic type that is not a float and not a named type; the model holds the dynamic type (`SyncKey.int`, `SyncKey.int64`), so the equality of keys is the equality of Go and a Lean `DecidableEq` (the `GoAny` of the package has no `DecidableEq`: floats, errors and structs). `Range` is not modelled: it needs a `SyncKey` as an `any`, which means a conversion in each generated `GoAny`, and a function literal that can stop the loop. `Load` is a call with two results that does not change the map; the others give the new map after their results.
- Decided: `atomic.Value` and `atomic.Pointer` are not modelled. `Value` needs the dynamic type of the first `Store` (a later `Store` of another type panics), which is a case of the `GoAny` of the package, and `Pointer[T]` is a pointer to a value with one owner.
- Decided: `url.Parse` and `URL.String` are a port of the code of Go, not an opaque function. The compiled model is then something that `run-diff` can compare with Go (an opaque function would give the same value in both for the same argument only by chance). The cost is that the port is trusted: the proofs are shallow (a URL or an error; the result of `String` is the function of the port), and the port can differ from Go for an input that the differential test did not reach. Go 1.24 is the reference (the version of go.mod and of CI).
- Decided: `url.Values`, `u.Query()` and `url.ParseQuery` are not modelled: the type is a `map[string][]string`, and the translator rejects a map of slices (a `v["a"]` is a second name for the memory of the map). A model that returns a value of this type would bypass the check, and `v["a"][0] = x` would then write memory that the model does not track. The rule is a part of the language support (#61 and the ownership rules), so this stays.
- Decided: the model of `regexp` is a parser and a backtracking matcher in Lean, not an opaque function of the pattern. A real matcher is needed for the same reason as the port of `url`: `run-diff` must be able to compare it with Go. The syntax is a subset (see `docs/subset.md`); a constant pattern outside the subset is an error in the translator, which checks it with `regexp/syntax` and a scan of the escapes, and a pattern that is not a constant gets a compile error from the model, which is written in `docs/trust.md` as the largest difference. The matcher has a fuel (a pattern with nested repetitions on a long text gives no match). The specs are shallow, as the issue says: no panic, a compile result or an error, and `NumSubexp + 1` submatches.
- Decided: `regexp.MustCompile` has the precondition `(Re.compile p).toBool = true`, so a function that calls it with a pattern that is a constant needs `//lean:may_panic` or a proof of the condition (`decide +kernel`, as in `Version`). A call at the level of the package (`var re = regexp.MustCompile(…)`) needs package-level variables with a value that is a call, which is #61 and not part of this tranche.
- Decided: `Find*` of a regexp gives an empty slice where Go gives a nil slice; the model has no nil slice, and `m == nil` is already an error (#61), so a program uses `len(m) == 0`.
- Not done (stays with #70): `url.Values` and `Query()`, `ResolveReference`, `JoinPath`, `Redacted`, `*url.Error` as a type; `sync.Map.Range`, `Swap`, `CompareAndSwap`, `Clear`, `atomic.Value`, `atomic.Pointer`, a pointer to an atomic and the functions with a pointer variable; `regexp` flags, Unicode classes, POSIX classes, the methods on `[]byte`, `FindAllStringSubmatch`, `FindAllStringIndex`, `Split`, `SubexpNames`, `ReplaceAllStringFunc`, `Longest`; a package-level `regexp.MustCompile` (#61).

### 8.27 Library models, tranche 7, part 2 (issue #59): files, environment, flags, loggers and `sync.Once`

- New in the model (`lean/Go2Lean/Os.lean`, each with a proved `@[spec]`): `os.Open`, `Create`, `OpenFile`, `ReadFile`, `WriteFile`, `Stat` (with `FileInfo`: `Name`, `Size`, `IsDir`), `Remove`, `Mkdir`, `MkdirAll`, `Getwd`, `Environ`, `LookupEnv`, `Setenv`, `Unsetenv`, `os.Args`; `f.Close`, `Sync`, `WriteString`, `Read` (in-out for the buffer); `io.ReadAll`, `io.WriteString`; `flag.Args`, `Arg`, `NArg`, `Duration`, `StringVar`, `IntVar`, `BoolVar`, `DurationVar`; `log.New`, `Default`, `SetFlags`, `SetPrefix`, `SetOutput`, `Panic`, `Panicf`, `Panicln` and the methods of `*log.Logger`; `sync.Once.Do`. `File` has a new case `opened`, and there are the types `Logger`, `FileInfo` and `Once`. `time.Since` and the methods of `time.Time` were done in 8.25.
- New in the translator: the calls and the types in `sys.go`; `once.Do`, `flag.*Var` and `r.Read(p)` as in-out calls in `state.go` (`stateOp` has a field `lead` for the reader of `r.Read(p)`, which the call does not write); `defer` of a call of a model of `Sys.lean` or `Os.lean` (`defer f.Close()`); the check of a read of the environment after `os.Setenv` in the same function; the messages for `flag.StringVar(p, …)` and `Do` through a pointer.
- Example `examples/osfiles` (22 functions and methods, `go_verify`, no proof by hand), a Go test, and a run in `run-diff` (the functions with an `io.Writer` parameter are skipped there, because they change files or the process). Golden tests: `osmodels` (the accepted forms) and `osreject` (each rejection); `sysreject` lost the three cases that are models now (`Once`, `defer fmt.Println`, `os.Open`).
- Survey, `go2lean needs -all ./...` on four modules, library functions with no model (places) and unsupported constructs (places), before (d5209ac) and after: `spf13/cobra` 19 (54) → 15 (40) and 91 (504) → 92 (499); `joho/godotenv` 15 (24) → 6 (14) and 21 (34) → 22 (34); `kelseyhightower/envconfig` 39 (89) → 39 (89) and 34 (69) → 34 (69) (it needs `reflect` and `time.ParseDuration`, not this tranche); `sirupsen/logrus` 55 (78) → 54 (77) and 92 (479) → 95 (484). The constructs go up in cobra, godotenv and logrus because the code that the calls reached is now translated.
- Decided: file contents, file errors, `os.Args`, `os.Environ()` and `flag.Args()` are `opaque`, and the specs say only that the call does not panic. The spec of `os.Getenv` says `r = envText key` (the same key gives the same value, on purpose). A spec that said `r = fileBytes name` would let a proof use that two reads of a file give the same bytes. The witness of an opaque error is an error, and the witness of data is empty, which is what Go gives for a file that does not exist: this lets `run-diff` compare the functions that read a name that no file has.
- Decided: `os.Open` gives a file that is never nil, as `os.Stdout` is (`File.opened name`). Go gives nil if the error is not nil. A nil `*os.File` is not in the model (the same decision as in 8.24: `f == nil` is an error), and the methods of a nil `*os.File` give an error in Go and do not panic, so a program that uses the file after the error is still the same in the model, except for the value of the error.
- Decided: `f.Read(p)` is an in-out call for `p`: the model gives the count (at most `len(p)`), an error, and the new `p`, with the bytes from the count on unchanged. This uses the same mechanism as `strings.Builder` (`stateOp`), with a `lead` argument that is not written. The other choice, a model of `Read` that does not change `p`, would be wrong for every program that reads the bytes after the call.
- Decided: the flags and the permissions of `os.OpenFile`, `Mkdir`, `MkdirAll` and `WriteFile` must be constants, and they are not in the model. A value of the type `os.FileMode` (a named type of another package) has no Lean type.
- Decided: `os.Setenv` and `os.Unsetenv` give an opaque error and change nothing. The model has no state for the environment (see 8.24), so the translator rejects `Getenv`, `LookupEnv` and `Environ` after them in the same function; a call through another function is not found, and is written in `docs/trust.md`. A state in `GoM` for the environment would change each model and each proof for a property that no contract states.
- Decided: `flag.StringVar(&x, …)` and the other `Var` functions are in-out calls for `x` (the operand of `&`), as `atomic.AddInt64(&x, d)` is. A pointer variable as the first argument is an error with its own message, because a pointer to a variable is a language feature (#61). `flag.Args()` is one `opaque` slice, and `flag.NArg()` and `flag.Arg(i)` follow it, so a proof knows `NArg() == len(Args())`.
- Decided: a `*log.Logger` has no state: a method that writes does nothing, as `fmt.Fprintf` does, and the setters do nothing. The getters `Flags()`, `Prefix()` and `Writer()` are not modelled, because they would give a value that the setters changed. `Fatal*` is `GoError.exit` (as `log.Fatal`) and `Panic*` is `GoError.panic`; the panic message is not known (the text is the formatted message). A `*log.Logger` field in a struct is an error when the struct needs a zero value, as for `*os.File`: a nil logger panics in Go, and the model has no nil logger.
- Decided: `sync.Once` is `structure Once where done : Bool`, and `Do` is an in-out call, as `strings.Builder` is. In 8.24 this was not possible because a method on a field needed a pointer, and 8.25 added in-out calls on fields (`c.mu` of a struct through a pointer: `c.once.Do(f)` works). `Do` of a `*sync.Once` is an error. The flag is not set when `f` panics, where Go sets it: the model has no `recover`, so a proof sees the difference only for a program that is already outside the model. A function literal that `Do` takes follows the rules of function values: it cannot change a variable around it, so a typical `once.Do(func() { x = 1 })` is an error with the reason of the closure check, not with a reason of `Do`.
- Decided: `defer f.Close()` and the other deferred calls of the models of `Sys.lean` and `Os.lean` are permitted. The call is a `GoM` term that is built at the `defer` (the arguments are evaluated there, as in Go) and run before each return. This is a part of the models: `defer f.Close()` is the usual use of `os.Open`. A deferred call of a function of the package is as before.
- Not done (stays with #59): the results of `fmt.Fprintf`, `f.Write` and the other calls that write (the decision of 8.24); `os.IsNotExist` and the other tests of the errors of `os` (they need the sentinels `fs.ErrNotExist` as the cause of an opaque error); `os.Rename`, `os.ReadDir`, `os.Executable`, `f.Seek`, `f.Stat`, `f.Name`; `bufio`; `flag.FlagSet`, `flag.Var`, `flag.NFlag`, `flag.Usage`; `l.Flags()`, `l.Prefix()`, `l.Writer()`; `sync.OnceFunc` and `OnceValue`; a package-level `var once sync.Once` (a package-level variable that a function changes is #61); a `*log.Logger` in a struct (zero value); a pointer to a variable as the first argument of `flag.StringVar`.

### 8.28 Library models, tranche 8, part 2 (issue #60): readers, `math` and `time`

- New in the model: `lean/Go2Lean/State.lean` (`bufferRead`, `bufferReadByte`, `bufferReadRune`, `bufferReadBytes`, `bufferReadString`, `bufferNext`, `bufferTruncate`, `bufferWriteTo`, `bufferReadAll`, `bytes.NewBuffer`; `StrReader` for `strings.Reader` and `bytes.Reader` with `stringsNewReader`, `bytesNewReader`, `strReaderRead`, `strReaderReadByte`, `strReaderReadRune`, `strReaderLen`, `strReaderSize`, and the `P` variants for a pointer; `GoString.decodeAt_width`), `Float.lean` (`mathTrunc`, `Round`, `Mod`, `Max`, `Min`, `Pow`, `Exp`, `Log`, `Log2`, `Log10`) and `Time.lean` (`Month`, `Weekday`, `Location`; the calendar `civilFromDays` and `daysFromCivil`; `Year`, `Month`, `Day`, `Hour`, `Minute`, `Second`, `Nanosecond`, `Weekday`, `YearDay`, `Date`, `Clock`, `time.Date`, `AddDate`, `Truncate`, `Round`, `Duration.Round`, `Compare`, `UTC`, `Local`, `In`, `Format`, `Parse`, `ParseDuration`, `Month.String`, `Weekday.String`). Each has a proved `@[spec]`.
- New in the translator: `internal/translate/state.go` (`strings.Reader` and `bytes.Reader` as `StrReader`; `Read(p)` writes two values, so a `stateOp` has a field `also` and `inoutArgs` gives both; `io.ReadAll(x)` and `io.Copy(w, &b)` on a buffer or a reader are in-out calls; `freshReader` and `freshSlice`), `sys.go` (the types `time.Month`, `time.Weekday` and `*time.Location`, the variables `time.UTC` and `time.Local`, the calls), `expr.go` (the check of the argument of `bytes.NewBuffer` and `bytes.NewReader`), and `internal/diff` (inputs and results of `*strings.Builder`, `*bytes.Buffer`, `*strings.Reader`, `*bytes.Reader` and `time.Time`, printed as text, unread bytes and seconds; the strings of the inputs have the elements of a time layout).
- Examples (`go_verify`, no proof by hand): `examples/readers` (15 functions), `examples/timefuncs` (19), `examples/timeparse` (4, not in `run-diff`), `examples/mathfuncs` (4, not in `run-diff`), and 7 new functions in `examples/floats`, each with a Go test. Golden tests: `readermodels`, `readerreject` and `datemodels`; `statereject` lost the case of `Truncate`.
- Decided: a `bytes.Buffer` holds its **unread** bytes, so a read removes bytes from the front and the model needs no read offset (a field would have changed each spec of 8.25). `Len`, `Bytes` and `String` are the unread part, as in Go. The cost is that `ReadByte` copies the array in the compiled model, which is slow only for a large buffer.
- Decided: an `io.Reader` stays opaque and has no state. A concrete reader becomes an `io.Reader` only if it is new (`strings.NewReader(s)`, `bytes.NewReader(b)`, `bytes.NewBuffer(b)`, `bytes.NewBufferString(s)`): then nothing else sees what a read does. A buffer or a reader that has a name is an error (a read through the interface would change it, and the model cannot give the change back). The alternative, an `io.Reader` that is an in-out parameter, needs a pointer to a variable or an interface that holds a pointer, which are language features (#61). `io.ReadAll(&b)`, `io.ReadAll(r)`, `io.ReadAll(strings.NewReader(s))` and `io.Copy(w, &b)` are exact because the translator knows the concrete type there.
- Decided: `bytes.NewBuffer(buf)` and `bytes.NewReader(b)` use the memory of the slice in Go, so the argument must be a new slice (a conversion, `make`, `nil`, a literal or a call); a slice that has a name is an error, because a later write through it would change what the buffer reads. `b.Next(n)` has the rules of `b.Bytes()`, and a read of a buffer does not count as a write of its memory for these rules (a read changes no byte).
- Decided: `math.Trunc`, `Round`, `Max`, `Min` and `Mod` are exact (`run-diff` compares them with Go for NaN, the infinities, `-0` and the limits: 880 calls); `Mod` is computed from the mantissas with integers because Lean has no `fmod`. `math.Pow`, `Exp`, `Log`, `Log2` and `Log10` are `opaque` functions of their arguments, because Go computes them in its own code (and `Exp` in assembly) and can differ from the C library in the last bit, so a model with the C library would be wrong for some inputs; `examples/mathfuncs` is not in `run-diff`. The constants (`math.MaxInt64`, `math.Pi`) are constants of Go and needed no model.
- Decided: the calendar is the proleptic Gregorian calendar of Go, in UTC, with the algorithm of days from civil dates, and the proofs know the ranges of the fields. The model has no time zones: `time.UTC` and `time.Local` are both UTC, and `t.UTC()`, `t.Local()` and `t.In(loc)` give `t` (written in `docs/trust.md`). A model of `time.LoadLocation` or `FixedZone` would give each `Time` a zone and change `==`, `Equal` and `Format`; no program of the survey needs it for a proof. `time.Date`, `AddDate` and `Round` stay at the limit of the range of the model, as `Add` does, and `run-diff` uses `int16` for the year and `int8` for the month and the day, where Go does not wrap.
- Decided: `Time.Format` is a port of Go's `nextStdChunk` and `appendFormat` for UTC, with all the elements of a layout (also `.000`, `,999`, `__2`, `002` and the offsets), so the common layouts give the text of Go, and a layout that is not a constant works too. `run-diff` compares 13 layouts and random layouts with the elements of a layout (720 calls with `examples/timefuncs`, no difference). `time.Parse`, `time.ParseDuration` and `Duration.String` are `opaque` (a proof knows that the same text gives the same result), because a port of the parser, with the errors of Go, is a large model for a result that a contract cannot use; this stays with #60.
- Decided: `run-diff` makes inputs of `*strings.Builder`, `*bytes.Buffer`, `*strings.Reader`, `*bytes.Reader` (from a string input) and `time.Time` (`time.Unix(sec, nsec).UTC()`, with the edge values of the years 1 and 9999, a leap day and the epoch). They print as the text, the unread bytes and `sec.nsec`, in Go and in the model, so the functions of `examples/state`, `examples/clock`, `examples/readers` and `examples/timefuncs` that take them are compared, not only proved (state 280 → 400 calls, clock 600 → 800).
- Survey, `go2lean needs -all ./...`, before (0e0ded0) and after, library functions with no model (places) and unsupported constructs (places): `dustin/go-humanize` 22 (44) → 19 (36) and 13 (68) → 13 (68); `olekukonko/tablewriter` 46 (114) → 45 (113) and 176 (1713) → 176 (1713); `tidwall/gjson` 2 (2) → 1 (1) and 70 (254) → 70 (254); `Masterminds/semver` 4 (4) → 4 (4) and 15 (64) → 15 (64).
- Not done (stays with #60): `UnreadByte`, `UnreadRune`, `ReadFrom` and `Cap` of `bytes.Buffer`; `Seek`, `ReadAt`, `UnreadByte`, `WriteTo` and `Reset` of `strings.Reader`; a reader that has a name as an `io.Reader` (the state of an interface); the `math` functions other than the ones above (`Sin`, `Cos`, `Cbrt`, `Hypot`, `Float64bits`, …); a real model of `time.Parse`, `time.ParseDuration` and `Duration.String`; `time.LoadLocation`, `time.FixedZone`, time zones, `Time.String`, `time.After` and `time.Timer`.

### 8.29 Shared memory, step 1 (issue #84): the `needs` reasons by the rule that accepts them

- New: each unsupported construct that shares memory has a rule of `docs/design/shared-memory.md` that would accept the use (`Error.Rule`, `internal/translate/shared.go`): `alias` (3.2), `borrow` (3.3), `move` and `copy-not-written` (3.4), `summary` (3.5), `list-walk` (3.6), `level-2` (4), and two more: `not-shared` (no memory is shared, the translation is missing, as in `a = append(a, b...)`) and `unclassified`. `go2lean needs` gives the rules of each construct, and a last section counts the uses by rule; `-json` has them in `rules` and `sharedMemory`. The messages of `check` do not change.
- The rule is a guess of a simple check at the place of the error, on the body of the function only: the variable at the root of a place (`x` in `x.f[i]`), the uses of a variable after the statement in the text or in a loop around it, the variables whose memory the function writes, the values that a variable takes, and a step from a variable to its own field (`p = p.Next`). It does not change what the translator accepts. Where the check cannot tell, the use is `unclassified`.
- Golden test: `cmd/go2lean/testdata/needs/shared` has a use for each rule.
- Not done: the uses that a function literal rejects (`closure.go`) have no rule yet.
- Survey, `go2lean needs -all ./...` on 27 modules from the module proxy (not the 39 modules of #62, which were on another machine): `BurntSushi/toml` 1.6.0, `Masterminds/semver/v3` 3.5.0, `armon/go-radix` 1.0.0, `blang/semver/v4` 4.0.0, `cespare/xxhash/v2` 2.3.0, `dustin/go-humanize` 1.1.0, `emirpasic/gods` 1.18.1, `fatih/color` 1.19.0, `go-chi/chi/v5` 5.5.0, `google/btree` 1.1.3, `google/uuid` 1.6.0, `gorilla/mux` 1.8.1, `hashicorp/golang-lru/v2` 2.0.7, `joho/godotenv` 1.5.1, `kelseyhightower/envconfig` 1.4.0, `kitproj/kit` 1.5.0, `mitchellh/mapstructure` 1.5.0, `olekukonko/tablewriter` 1.1.5, `pelletier/go-toml/v2` 2.4.3, `pkg/errors` 0.9.1, `sirupsen/logrus` 1.10.2, `spf13/cobra` 1.10.2, `spf13/pflag` 1.1.0, `tidwall/btree` 1.8.2, `tidwall/gjson` 1.21.3, `urfave/cli/v2` 2.27.7, `gopkg.in/yaml.v3` 3.0.1. Places (modules): `borrow` 1406 (20), `summary` 679 (22), `move` 589 (25), `alias` 283 (19), `level-2` 208 (17), `unclassified` 204 (18), `not-shared` 186 (18), `list-walk` 82 (3), `copy-not-written` 23 (7); 3660 in all. `tablewriter` has 625 of the borrows (`t.logger.Debugf(…)`: a call that writes the field `t.logger`). The list walks are in `emirpasic/gods` (56), `tidwall/btree` (25) and `spf13/cobra` (1). Most of the uses of `level-2` are a pointer that goes into a field while the first name is still used (149, most of them the parent pointers of the trees of `gods`), and pointer comparisons (45).
- By step of the design (section 6): step 2 (borrows) 1406, step 3 (aliases) 283, step 4 (moves and copies that are not written) 612, step 5 (summaries) 679.
- Proposed (Alex decides): step 2 first, then step 4 before step 3, because moves are in 25 of the 27 modules and aliases are fewer. The list walk (82 places in 3 modules, two of them container libraries) stays after level 2 (208 places in 17 modules): the open question of section 8 of the design has the answer no.

### 8.30 Shared memory, step 2 (issue #85): places as in-out call arguments

- New: the argument of a call that writes it can be a place (`internal/translate/borrow.go`): a field (`fill(p.items)`), an element of a slice (`fill(rows[i])`), a part of a slice (`sort.Ints(a[:k])`), and the address of a place (`set(&x)`, `set(&p.conf)`), also as the value receiver of a method with a pointer receiver (`c.Add(1)`). The call gets the value at the place, and the final value goes back to the place after the call. The model of memory does not change, and no existing example or proof changed.
- Lean: `Slice.extract` (a part as a value; it is `Slice.slice`) and `Slice.splice` (write `b` over the elements `lo` to `hi`) in `lean/Go2Lean/Sub.lean`, with proved specs (`extract_spec`, `splice_spec`: the size and each element), and `splice_extract` (a call that writes nothing leaves the slice as it was). `&x` is `some x`, and the write back is `r.getD default`, as a contract reads a pointer.
- The overlap check (design 3.3) replaces "the same slice two times in one call" for a call of a function whose writes are known: two arguments (the receiver too) whose places overlap, where the call writes one, are an error. Two places overlap if one is a prefix of the other, or both are elements or parts of one slice. Only arguments whose type can hold a slice, a map, a pointer or an interface count. Two arguments that the call does not write can now share memory (`slices.Equal(a, a)`). For a call of a function value or an interface method, the old check stays.
- Also rejected, with a message that says why: a place in a map entry, an array or a variable of the package; an index or a bound with a call, or that reads a variable that the call writes (the write back evaluates it again); a place in a parameter that is a struct or an array value (the caller sees the writes to its slices, and the model has a copy).
- `&x` and a pointer method on a value, where the call does not write the pointer, stay errors: the function could keep the pointer. Their rule is now `summary` (step 5), not `borrow`.
- Golden tests: `borrow` (each accepted form; its output builds in Lean) and `borrowreject` (each rejected form). `slicesshare`, `sortreject` and `osreject` changed: `slices.Equal(a, a)` and `f.Read(b[1:])` translate now. `cmd/go2lean/testdata/needs/shared`: the two borrows translate, so the rule `borrow` has no use.
- Example: `examples/borrow` (a part of a slice, a prefix, a field, an element, `&x`, a pointer method on a value), with Lean proofs in `lean/Examples/Proofs/Borrow.lean`, and in the differential test (280 calls, no difference).
- Survey, the 27 modules of 8.29 again (`pkg/errors` with a `go.mod` added, because it has none): `borrow` 1404 places in 20 modules before (8.29 counted 1406), 0 after. Of the 1404, 939 translate now (no shared-memory error at the place): `tablewriter` 614, `gods` 144, `yaml.v3` 47, `go-toml` 24, `cobra` 20, `urfave/cli` 19, `golang-lru` 17, `chi` 14, `BurntSushi/toml` 9, `logrus` 8, `kit` 6, `gjson` 6, `tidwall/btree` 4, `mux` 3, `uuid` 2, `xxhash` 1, `go-radix` 1. 421 are `&x` or a pointer method on a value where the call only reads: now `summary`. 46 stay errors (`unclassified`): overlaps, map entries, variables of the package, parts of arrays.
- The overlap check finds 112 places that the translator accepted before and rejects now (`unclassified`), most of them `t.f(t.field)` where `f` writes `t` (78 of them in `tablewriter`). They were not sound: `f` can write through `t` the memory that the copy of the field has. 12 more places are new errors of other rules (8 `alias`, 4 `move`), because a function with a borrow now writes a slice, so a slice expression in it is an error.
- A fix on the way: a call of a method of another package of the program had no receiver in the model (`T.A.C.Get` for `w.c.Get()`), so its Lean did not build. Now it has the receiver, as for a method of the package. So 121 calls of such a method with a pointer receiver on a value are now errors (`summary`), as for a method of the package; before, `needs` did not see them.
- All rules, before and after: 3658 and 2968 places. `summary` 679 to 1221, `move` 588 to 607, `unclassified` 204 to 351, `alias` 283 to 291, `level-2` 208 to 207; the others did not change.
- Not done: a pointer parameter that the callee sets to another pointer (`p = q`) gives the caller the value at `q` in the model, and Go does not. This was so before for pointer variables, and it is so for `&x` now. The same for a struct value parameter with a slice field that a function writes (`s.items[0] = 1` with `s S`): the caller sees the write in Go, and not in the model. An issue should add a check for both.
