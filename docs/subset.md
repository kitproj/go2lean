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
| Functions, multiple and named results, methods with value receivers | No recursion yet. |

## Shared memory

A slice parameter that a function writes (`a[i] = v`, a swap, or a call that writes it) is returned by the Lean function, and the caller takes it back. This is the same as Go when no other slice shares the memory. The translator rejects the code where memory can be shared:

- a copy of a slice variable (`b := a`),
- a slice expression (`a[i:j]`),
- `append` other than `a = append(a, …)` on a local slice,
- a return of a slice parameter,
- the same slice two times in one call,
- a slice in a struct literal.

## Not yet

| Construct | Issue |
|---|---|
| Maps, strings, `error` values, `//lean:may_panic` | #12 |
| Pointers, pointer receivers, closures, `defer`, shared memory | #5 |
| Interfaces, generics, other packages, the standard library | #6 |
| Goroutines, channels, `select`, `sync` | #7 |
| Recursion, labels, `goto`, `fallthrough` | not in an issue yet |
