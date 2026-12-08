# What a go2lean proof means, and what you must trust

A proof from go2lean says: **the Lean model of your Go function satisfies its contract.** The contract is the `//lean:requires` and `//lean:ensures` comments, plus two obligations that every function has:

- the function does not panic (no division by zero, no index out of range), and
- every loop terminates (its `//lean:decreases` measure gets smaller).

The proof is about your Go code only if the model does what the Go code does. That depends on these parts:

| Part | What it does | How it is checked |
|---|---|---|
| The Lean kernel | Checks each proof. | Lean's own trust base. The axiom check (`lean/scripts/CheckAxioms.lean`) fails if a proof uses `sorry` or an axiom other than `propext`, `Classical.choice` and `Quot.sound`. So a `bv_decide` or `native_decide` proof is rejected. |
| The `Go2Lean` library | The model of Go: integer types, `goDiv`, `goMod`, `conv`, `Slice`, and the specs of its operations. | The specs are proved in Lean. The definitions are compared with Go by the differential test. |
| The translator | Makes the Lean model from the Go source. The ownership checks (no shared memory) are part of it. | The golden tests, and the differential test (not yet for functions with pointers): `go2lean run-diff` runs the Go functions and their Lean models on the same inputs (edge values such as `MinInt64`, and random values) and compares the results, panics included. CI runs it on all the examples. A test checks that it finds a translator defect that is put in on purpose. |
| `go/types` | Type-checks the Go code and the contracts. | It is the Go type checker. |
| Trusted contracts (`//lean:trusted`) | A contract that is not proved. | The axiom check lists each one that a proof uses. |
| Standard library models (`lean/Go2Lean/Std.lean`) | The model of a Go library function, such as `sort.Ints`. | The spec of each model is proved in Lean; the differential test compares the model with Go. |
| String models (`lean/Go2Lean/Strings.lean`) | String `+` (`GoString.concat`), `strings.Split` (`Strings.split`), `strings.HasPrefix` (`Strings.hasPrefix`), `strings.Index` (`Strings.index`), `strings.Cut` (`Strings.cut`), `strconv.ParseUint` (`Strconv.parseUint`) and `fmt.Errorf` (`errorf`). Each is a model of what the Go function computes, not a translation of its Go source. | The specs are proved in Lean; for example `Strconv.parseUint_spec`: the error is nil if and only if the string is a numeral with a value less than 2^bitSize, and then the result is that value. `examples/text` calls each function, and the differential test compares the models with Go on strings with digits, separators, numbers at the limits of the bit sizes, and bytes that are not valid UTF-8. |

## Known limits of the model

- **Shared memory.** A slice and a pointer are values with one owner in the model. The translator rejects the Go code where two of them can share memory and a write through one can be seen through the other (see `docs/subset.md`). Structures with more than one owner (a doubly linked list, a graph) are not supported.
- **`defer` and panics.** A deferred call runs before each return, but not on a panic: the model has no `recover`, so a panic ends the program.
- **Map order.** `range` over a map uses an order that the proofs do not know (`GoMap.order`, defined with `Classical.choose`), so a proof holds for each order. The compiled model, which only the differential test runs, uses the order of the entries (`implemented_by`).
- **Strings.** A string is its bytes. The rune decoder (`GoString.decodeAt`) follows `utf8.DecodeRune`; the differential test compares it with Go on strings with bytes that are not valid UTF-8.
- **The text of errors.** The model does not know the text of `fmt.Errorf`: it is `sprintfText` of the format and the arguments, an `opaque` function. A `strconv` error has the text of Go, but with `quoteText s` (also `opaque`) in place of `strconv.Quote(s)`. So a proof cannot depend on these texts. The compiled model prints a marker, and the differential test reads it as any text.
- **`strconv.ParseUint`.** The base must be a constant from 2 to 36; the translator rejects base 0 (a prefix such as `0x`, and `_` between digits).
- **Memory.** `append` panics in the model when a length gets to 2^63 − 1; a real program runs out of memory before that.
- **Concurrency.** The model of a concurrent program is a state machine with one step for each channel, `WaitGroup` or mutex operation. The local steps of a goroutine (assignments and jumps) run at once with its next visible step: they cannot change what the other goroutines can do. The proof covers all the interleavings: compiled code computes a certificate (the reachable states, their successors and their layers), and the Lean kernel checks that it starts at the initial state and is closed under steps. The code that computes the certificate is not in the trust base: a wrong certificate fails the kernel check.
- **Liveness.** `S.terminates` proves that every execution ends, in every schedule, and `S.locksGranted` that a goroutine that waits at a `Lock` gets it. There are no fairness assumptions, so programs that run forever have no liveness proofs yet.
- **The differential test is a test.** It can miss a difference that its inputs do not reach. It uses equal values and edge values on purpose, because most differences are at a boundary.
