# The Go subset

go2lean translates the Go constructs in the first table. For any other construct it gives an error with the position and the issue that adds it. It never drops code.

| Supported | Notes |
|---|---|
| `bool`, `int`, `int8` … `int64`, `uint`, `uint8` … `uint64` | `int` and `uint` are 64 bits. Overflow wraps, as in Go. |
| `+ - * / % & \| ^ &^ << >>`, comparisons, `&& \|\| !` | `/` and `%` panic on zero. Shift counts must be constants less than the width. |
| Conversions between integer types | Modulo 2^n, as in Go. |
| Constants, `min`, `max`, `panic` | |
| Structs (values), struct literals, field assignment | |
| Slices and arrays: `len`, `a[i]`, `a[i] = v`, `make`, literals, `a = append(a, …)` | A slice is a value in the model; see "Shared memory" below. |
| `if`, `switch` (with and without a tag), `for` with `//lean:decreases`, `range` over slices, arrays and integers, `break`, `continue`, `return` | No labels, `goto` or `fallthrough`. |
| Functions, multiple and named results, methods with value and pointer receivers | No recursion yet. |
| Pointers to values of the package: `&T{…}`, `new(T)`, `nil`, `*p`, `p.f`, `p == nil`, `p != nil`, writes through pointers | See "Pointers" below. |
| Generic functions, types and methods with the constraints `any` and `comparable` | Lean implicit type parameters with `Inhabited` (and `DecidableEq`). A contract can use `==` only where Go can. |
| Interfaces of the package, method calls on them, type switches, type assertions, `== nil` | A closed sum type: the struct types of the package that implement the interface (value receivers), or nil. |
| Calls and struct types of other packages of the program (import paths with a domain) | Translate each package with the same `-root`. The proofs use the contracts of the other package. |
| `sort.Ints` | A Lean model with a proved spec (`lean/Go2Lean/Std.lean`). |
| `//lean:trusted` | The body is not translated; the contract is an axiom that the axiom check lists. |
| Concurrent programs: a `//lean:system` function and the functions that it starts with `go`; buffered and unbuffered channels (`make`, `<-`, `close`, `range`, `v, ok := <-ch`), `sync.WaitGroup`, `sync.Mutex`, `defer` of these calls | A state machine. See "Concurrency" below. |
| `defer f(args)` at the top level of a function | The arguments are evaluated at the `defer`; the call runs before each `return`. It does not run on a panic, because the model has no `recover`. |

## Shared memory

A slice parameter that a function writes (`a[i] = v`, a swap, or a call that writes it) is returned by the Lean function, and the caller takes it back. This is the same as Go when no other slice shares the memory. The translator rejects the code where memory can be shared:

- a copy of a slice variable (`b := a`),
- a slice expression (`a[i:j]`),
- `append` other than `a = append(a, …)` on a local slice,
- a return of a slice parameter,
- the same slice two times in one call,
- a slice in a struct literal.

## Pointers

A pointer `*T` is a value with one owner in the model (`Option T`), like a box in Rust. A linked list or a tree is a nested value. A method with a pointer receiver, or a function that writes through a pointer parameter, returns the final value, and the caller takes it back.

The translator rejects the code where two pointers to the same value can both be used:

- in a function that writes through a pointer, a copy of a pointer (other than a move, such as `l.head = &Node{Next: l.head}` or `l.head = l.head.Next`),
- a return of a pointer that is not new (new: `&T{…}`, `new(T)`, `nil`, a call result, or a local variable that holds only such values),
- the same pointer two times in one call,
- the address of a variable (`&x`), and a comparison of two pointers (the model has no pointer identity).

A function that only reads can copy pointers, for example to walk a list. A cycle cannot be built.

## Concurrency

A function with `//lean:system` in its doc comment starts a concurrent program. It and the functions that it starts with `go` become a state machine (`lean/Go2Lean/Conc.lean`): one step is one channel, `WaitGroup` or mutex operation of one goroutine, so the steps of the goroutines interleave in each possible order. A send on an unbuffered channel and its receive are one step. As in Go, the program ends when the `//lean:system` function returns.

- `go2lean explore` searches all the interleavings and prints the steps to a deadlock or a panic, with their Go positions.
- The proof stub `S.safe` proves that no reachable state is deadlocked or panicked (send on a closed channel, close of a closed channel, a negative `WaitGroup` counter, unlock of an unlocked mutex).
- With `//lean:terminates` also in the doc comment, the stub `S.terminates` proves that every execution, in every schedule, ends with each goroutine at its end (`Conc.Terminates`). Its corollary `S.locksGranted` is a liveness property (`leads_to`): a goroutine that waits at a `Lock` gets the lock (`Conc.LeadsTo`, `Conc.lock_leadsTo`). See `examples/mutex`.

How the proofs work: compiled Lean code computes a certificate, which is the list of all the reachable states, with the successors and a layer for each state (`conc_cert%`). The Lean kernel then checks the certificate (`Conc.checkCert`): the first state is the initial state, each successor is in the list, no state is deadlocked or panicked, and for termination each step goes to a lower layer. `Conc.cert_safe` and `Conc.cert_terminates` prove that this check is sufficient. The code that computes the certificate is not trusted: if it is wrong, the kernel check fails.

Limits: the goroutines share no memory (only channels, `WaitGroup` and `Mutex`), so there are no data races; values are integers and booleans (no overflow); the number of reachable states must be finite and small (the mutex example has 250 states, and its proofs take about 3 seconds); no `select`, no `context` package, no calls other than `go` in these functions, no `//lean:always` properties yet. Liveness is proved only through termination: a program that runs forever (a server loop) cannot have `//lean:terminates`, and there are no fairness assumptions.

## Not yet

| Construct | Issue |
|---|---|
| Maps, strings, `error` values, `//lean:may_panic` | #12 |
| Shared memory that more than one owner writes (a doubly linked list, a graph), `recover` | not in an issue yet |
| Closures and function values (use `//lean:trusted` for now) | not in an issue yet |
| Interfaces of other packages, embedded structs, constraints other than `any` and `comparable`, most of the standard library | not in an issue yet |
| `select`, `context`, shared memory between goroutines, `//lean:always` safety properties | not in an issue yet |
| Liveness of programs that do not terminate (fairness, general `eventually` and `leads_to` contracts) | not in an issue yet |
| Recursion, labels, `goto`, `fallthrough` | not in an issue yet |
