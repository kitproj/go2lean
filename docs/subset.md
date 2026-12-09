# The Go subset

go2lean translates the Go constructs in the first table. For any other construct it gives an error with the position, if the code is in scope. The error tells you to upgrade go2lean, and then to add a 👍 to the open issue that adds the construct or model, or to open an issue. It never drops code that a proof depends on.

**Scope.** In a package with `//lean:` contracts, the functions with a `//lean:` directive are the roots, and go2lean translates everything that they use: functions, methods, types and variables, and the methods of an interface that a call can reach. An unsupported construct in that code is an error. Code that nothing verified uses is not an error: if it translates, it is translated as before; if it does not, go2lean leaves it out without a message, and so it leaves out the code that uses it. So you can add a contract to one function of a package that also has channels, function values in a struct or types that go2lean does not support yet. A package with no contracts at all is strict: each unsupported construct is an error.

| Supported | Notes |
|---|---|
| `bool`, `int`, `int8` … `int64`, `uint`, `uint8` … `uint64` | `int` and `uint` are 64 bits. Overflow wraps, as in Go. |
| `+ - * / % & \| ^ &^ << >>`, comparisons, `&& \|\| !` | `/` and `%` panic on zero. A shift count is a constant less than the width, or a value of an unsigned type: a count of the width or more gives 0 (or -1 for `>>` of a negative value), as in Go. |
| Conversions between integer types | Modulo 2^n, as in Go. |
| Constants, `min`, `max`, `panic` | |
| Package-level variables that no function changes, with a value that has no call (lookup tables) | A Lean definition. An array also gets a lemma for its size. A variable that a function changes is shared state, which the model does not have. |
| Slice expressions `s[lo:hi]` on strings, and `a[lo:hi]` on slices that only read | A copy in the model. On a slice it is permitted only in a function that writes no slice and does not return the slice expression, so no write can be seen through it. `hi` must not be more than `len(a)` (the model has no capacity). |
| `string(p)` and `[]byte(s)` for `p []byte` | Copies, as in Go. |
| 3-index slices `a[lo:hi:max]` | The model has no capacity, so it panics if `max > len(a)` (Go panics only if `max > cap(a)`). The value is `a[lo:hi]`. |
| Append functions: a function that returns `append(p, …)` on its slice parameter `p` (or `p`, or the result of another append function on `p`) | The caller must assign the result to the same variable, `v = F(v, …)`, or return it from an append function for the same parameter. Then the old slice has no other name, so the memory that Go shares cannot be seen. |
| Generic functions whose constraints are unions of types, such as `[T string \| []byte]` | Translated once for each combination of the types (`F_string`, `F_slice_byte`). A call uses the instance of its type arguments. |
| `uintptr` | 64 bits, as on the platforms of the releases. |
| Loop conditions with calls or slice expressions | The condition is evaluated at the start of each iteration in the model; the invariant does not repeat it. |
| Structs (values), struct literals, field assignment | |
| Slices and arrays: `len`, `a[i]`, `a[i] = v`, `make`, `make([]T, n, c)`, literals, `a = append(a, …)` | A slice is a value in the model; see "Shared memory" below. The model has no capacity: `make([]T, n, c)` panics if `n` is negative or `c` is less than `n`, as Go does, and then ignores `c`. |
| Named types that are not structs: `type ID string`, `type Kind uint8`, `type IDs []string`, `type M map[string]int`, `type Grid [3]int`, their methods (value and pointer receivers), conversions, and constants (`iota`) | See "Named types" below. |
| Maps: `make`, literals, `m[k]`, `v, ok := m[k]`, `m[k] = v`, `m[k]++`, `delete`, `len`, `m == nil`, `range` | A map is a value in the model, as a slice is. A write to a nil map panics, as in Go. See "Maps" below. |
| Strings: literals, `len(s)`, `s[i]` (a byte), `==`, `<` and the other comparisons, `range` over the runes, `+` | See "Strings" below. |
| `error` values: `nil`, `errors.New`, `fmt.Errorf` (also with `%w`), `err == nil`, `err != nil`, `err == ErrX` for a sentinel, `err.Error()`, `errors.Is`, `errors.As`, `errors.Unwrap`, `errors.Join`, error types of the package | Lean models with proved specs (`lean/Go2Lean/Errors.lean`). See "Errors" below. |
| `if`, `switch` (with and without a tag), `for` with `//lean:decreases`, `range` over slices, arrays, integers, maps and strings, `break`, `continue`, `return` | No labels, `goto` or `fallthrough`. See "Loops" below. |
| Functions, multiple and named results, methods with value and pointer receivers | No recursion yet. |
| Pointers to values of the package: `&T{…}`, `new(T)`, `nil`, `*p`, `p.f`, `p == nil`, `p != nil`, writes through pointers | See "Pointers" below. |
| Generic functions, types and methods with the constraints `any`, `comparable` and `cmp.Ordered` | Lean implicit type parameters with `Inhabited` (and `DecidableEq`; for `cmp.Ordered` also `GoOrdered`, the order of Go). A contract can use `==` only where Go can, and `<` on a `cmp.Ordered` type parameter. A `cmp.Ordered` type argument must be an integer type or `string`; a type argument with a float is an error. |
| Interfaces of the package, method calls on them, type switches, type assertions, `== nil` | A closed sum type: the struct types of the package that implement the interface (value receivers), or nil. |
| `nil` for a pointer, a map, a slice, an error, a function value, an interface of the package and `any`; `== nil` and `!= nil` on a pointer, a map, an error, an interface of the package and `any` | See "Nil" below. |
| Values of type `any` (basic types, structs and named types of the package, errors), `x.(T)`, `v, ok := x.(T)` and `switch v := x.(type)` on `any` and on `error` | See "Any and type assertions" below. |
| Calls and struct types of other packages of the program (import paths with a domain) | Translate each package with the same `-root`. The proofs use the contracts of the other package. |
| `sort.Ints` | A Lean model with a proved spec (`lean/Go2Lean/Std.lean`). |
| Function literals and function values: `func(x int) int { … }`, a variable or parameter of a function type, a call of it, a named function used as a value, a function that returns a function | A Lean function that can panic (`A → GoM B`). A function literal uses the variables around it by their value, so go2lean rejects the code where Go and the model can differ. See "Function values" below. |
| `sort.Slice`, `sort.SliceStable`, `slices.SortFunc`, `slices.SortStableFunc`, `sort.Search`, `slices.IndexFunc`, `slices.ContainsFunc`, `slices.DeleteFunc` | Lean models with proved specs (`lean/Go2Lean/Funcs.lean`). See "Function values" below. |
| `sort.Sort(T(x))` and `sort.Stable(T(x))` for a named slice type `T` of the package with `Len`, `Less` and `Swap` in the standard form | The model of `sort.Slice` with the `Less` method as the less function. The type and its three methods are also translated, as for any named type. See "Function values" below. |
| `strings.IndexFunc`, `strings.LastIndexFunc`, `strings.TrimFunc`, `strings.TrimLeftFunc`, `strings.TrimRightFunc`, `strings.Map`, `strings.FieldsFunc` | Lean models with proved specs (`lean/Go2Lean/StringsFunc.lean`), over the runes of the string. See "Function values" below. |
| `sort.Strings`, `slices.Sort`, `slices.Contains`, `slices.Index`, `slices.Equal`, `slices.Clone`, `slices.Reverse`, `slices.Insert`, `slices.Delete`, `maps.Clone`, `maps.Copy`, `cmp.Compare`, `cmp.Or` | Lean models with proved specs (`lean/Go2Lean/Slices.lean`). The element type of `slices.Sort` and the type of `cmp.Compare` must be an integer type or `string`. See "Shared memory" below. |
| `strings.Split`, `strings.HasPrefix`, `strings.HasSuffix`, `strings.Index`, `strings.Contains`, `strings.Cut`, `strings.TrimPrefix`, `strings.TrimSuffix`, `strings.TrimSpace`, `strings.Join`, `strings.ToLower`, `strconv.ParseUint`, `strconv.ParseInt`, `strconv.Atoi`, `strconv.Itoa` | Lean models with proved specs (`lean/Go2Lean/Strings.lean`). See "Strings" below. |
| `strings.Replace`, `strings.ReplaceAll`, `strings.SplitN`, `strings.EqualFold`, `strings.Fields`, `strings.Repeat`, `strings.LastIndex`, `strings.IndexByte`, `strings.Count`, `strings.ToUpper`, `strings.Trim`, `strings.TrimLeft`, `strings.TrimRight`, `strconv.FormatInt`, `strconv.FormatUint`, `strconv.ParseBool`, `strconv.FormatBool`, `strconv.Quote`; `[]rune(s)`, `string(runes)`, `string(r)` for a rune | Lean models with proved specs (`lean/Go2Lean/StringsMore.lean`). See "Strings" below. |
| `bytes.Equal`, `bytes.Compare`, `bytes.HasPrefix`, `bytes.HasSuffix`, `bytes.Contains`, `bytes.Index`, `bytes.LastIndex`, `bytes.IndexByte`, `bytes.Count`, `bytes.TrimSpace`, `bytes.TrimPrefix`, `bytes.TrimSuffix`, `bytes.Trim`, `bytes.TrimLeft`, `bytes.TrimRight`, `bytes.Split`, `bytes.Fields`, `bytes.Join`, `bytes.Repeat`, `bytes.ToLower`, `bytes.ToUpper`, `bytes.EqualFold` | Lean models with proved specs (`lean/Go2Lean/Bytes.lean`): the models of `strings` on the bytes. See "Shared memory" below. |
| `fmt.Sprintf`, `fmt.Sprint` | The model does not know the text. See "Errors" below. |
| `fmt.Print`, `fmt.Println`, `fmt.Printf`, `fmt.Fprint`, `fmt.Fprintln`, `fmt.Fprintf`, `log.Print`, `log.Println`, `log.Printf`, `w.Write(p)`, `io.Copy(w, r)`, `flag.Parse` | Output, as a statement (also `_, _ = …`). The model writes nothing and the proof does not depend on the text. The results (the count and the error) are not available. See "Input, output, exit and mutexes" below. |
| `os.Exit`, `log.Fatal`, `log.Fatalf`, `log.Fatalln` | The program ends (`GoError.exit`). The contract needs `//lean:may_panic`. |
| `os.Getenv`, `flag.String`, `flag.Int`, `flag.Bool`, `time.Now`, `os.Stdin`, `os.Stdout`, `os.Stderr` | Inputs that the model does not know (opaque values). |
| `sync.Mutex` and `sync.RWMutex`: `Lock`, `Unlock`, `RLock`, `RUnlock` (also with `defer`), as a field, a package-level variable, or a pointer; `io.Writer`, `io.Reader`, `*os.File` and `time.Time` as types | In code that is not `//lean:system`, a mutex has no state: the calls do nothing. |
| `sync/atomic`: `Load`, `Store`, `Add`, `Swap`, `CompareAndSwap` of `atomic.Int32`, `Int64`, `Uint32`, `Uint64` and `Bool`, and the functions of `sync/atomic` with `&x` (`atomic.AddInt64(&x, d)` and the like); `sync.Map`: `Load`, `Store`, `LoadOrStore`, `LoadAndDelete`, `Delete` | In code that is not `//lean:system`, one goroutine: an atomic operation is a plain operation. See "Atomics and sync.Map" below. |
| `net/url`: `url.Parse`, `URL.String`, `Hostname`, `Port`, `EscapedPath`, `IsAbs`, the fields of `url.URL`, `*url.Userinfo` (`url.User`, `url.UserPassword`, `Username`, `Password`, `String`), `url.QueryEscape`, `PathEscape`, `QueryUnescape`, `PathUnescape` | A port of the algorithms of Go. See "Net/url and regexp" below. |
| `regexp`: `Compile`, `MustCompile`, `MatchString`, `QuoteMeta`, and the methods `MatchString`, `FindString`, `FindStringIndex`, `FindStringSubmatch`, `FindStringSubmatchIndex`, `FindAllString`, `ReplaceAllString`, `ReplaceAllLiteralString`, `NumSubexp`, `String` of `*regexp.Regexp` | A backtracking matcher for the syntax of Perl that Go has. See "Net/url and regexp" below. |
| `strings.Builder` and `bytes.Buffer`: `WriteString`, `WriteByte`, `WriteRune`, `Write`, `Reset`, `Grow`, `String`, `Len`, `Bytes` (buffer only), `bytes.NewBufferString`, and `fmt.Fprint`, `Fprintln`, `Fprintf` with one as the writer | See "Strings.Builder and bytes.Buffer" below. |
| `float64` and `float32`: `+ - * /`, `==`, `!=`, `<`, `<=`, `>`, `>=`, constants, conversions to and from integers and between the two, `math.Abs`, `Floor`, `Ceil`, `Sqrt`, `IsNaN`, `IsInf`, `Inf`, `NaN`, `strconv.FormatFloat`, `strconv.ParseFloat` | Lean `Float` and `Float32`. A proof knows no value or order of a float. See "Floats" below. |
| `time.Duration` (constants, arithmetic, `Nanoseconds`, `Microseconds`, `Milliseconds`, `Seconds`, `Minutes`, `Hours`, `Abs`, `Truncate`, `String`); `time.Time` (`Add`, `Sub`, `Before`, `After`, `Equal`, `IsZero`, `Unix`, `UnixMilli`, `UnixNano`); `time.Unix`, `time.Since`, `time.Until`, `time.Sleep` | See "Time" below. |
| `unicode/utf8` (all functions); `unicode.IsLetter`, `IsDigit`, `IsNumber`, `IsSpace`, `IsUpper`, `IsLower`, `IsPrint`, `ToUpper`, `ToLower` and `To`; `math/bits` (all functions except `Div` and `Rem`) | Translations of copies of their Go source (`std/`), with proved contracts. No model is trusted. See "Standard library packages from their source" below. |
| `path.Join`, `path.Base`, `path.Clean`, `path.Dir`, `path.IsAbs`, `path.Split`, `path.Ext` | Lean models with proved specs (`lean/Go2Lean/Path.lean`). |
| `//lean:trusted` | The body is not translated; the contract is an axiom that the axiom check lists. |
| `//lean:may_panic` | The contract permits a panic: the postcondition is true when the function returns. A caller that must not panic cannot use it. |
| Concurrent programs: a `//lean:system` function and the functions that it starts with `go`; buffered and unbuffered channels (`make`, `<-`, `close`, `range`, `v, ok := <-ch`), `sync.WaitGroup`, `sync.Mutex`, `defer` of these calls | A state machine. See "Concurrency" below. |
| `defer f(args)` at the top level of a function | The arguments are evaluated at the `defer`; the call runs before each `return`. It does not run on a panic, because the model has no `recover`. |

## Shared memory

A slice parameter that a function writes (`a[i] = v`, a swap, or a call that writes it) is returned by the Lean function, and the caller takes it back. This is the same as Go when no other slice shares the memory. The translator rejects the code where memory can be shared:

- a copy of a slice variable (`b := a`),
- a slice expression (`a[i:j]`) in a function that writes a slice or returns the slice expression,
- `append` other than `a = append(a, …)` on a local slice,
- a return of a slice parameter,
- the same slice two times in one call,
- a slice in a struct literal.

The library functions follow these rules:

- `slices.Clone` and `maps.Clone` make a copy, as in Go, so the result can have a new name (`b := slices.Clone(a)`).
- `sort.Ints`, `sort.Strings`, `slices.Sort`, `slices.Reverse` and `maps.Copy` write their first argument, as a function of the package that writes a slice parameter: the argument is in-out.
- `slices.Insert` and `slices.Delete` are append functions: the result can share memory with the slice argument. The translator permits them only as `v = slices.Insert(v, …)` on a local slice `v`, and as `return slices.Insert(p, …)` in an append function for its parameter `p`. On another slice parameter they are rejected, because Go moves the elements in the caller's memory. A function that calls them is a function that writes a slice, so it cannot have a slice expression. Go 1.22 and later write zero values after the new length in `slices.Delete`. With these rules no code can read them, so the model does not have them.

In Go the results of `bytes.TrimSpace`, `bytes.TrimPrefix`, `bytes.TrimSuffix`, `bytes.Trim`, `bytes.TrimLeft`, `bytes.TrimRight`, `bytes.Split` and `bytes.Fields` share memory with the argument. The model gives a copy, as for a slice expression `a[i:j]`. So the same rules apply: these calls are rejected in a function that writes a slice, and a function cannot return such a result or a slice expression, or put it in a struct or a slice, also through a local variable, an element or a `range` value. A use that only reads, such as `len(bytes.TrimSpace(p))` or `string(bytes.TrimSpace(p))`, is permitted. Go gives a nil slice for some empty results; the model has no nil slice that is different from an empty slice.

The same rules apply to maps: a copy of a map variable, a return of a map parameter, and the same map two times in one call are rejected. A map of slices, maps or pointers is rejected, because `m[k]` would be a second name for the same memory.

## Function values

A function type `func(A, B) C` is a Lean function `A → B → GoM C`: a call can panic. A function with no parameters takes a `Unit`. A function literal `func(x int) int { … }` is a Lean `fun`, with the same translation of its body as a function has (`return`, loops with `//lean:decreases`, and the other statements). A named function of the package can be used as a value, if it does not write a slice or pointer parameter and is not generic. A function value can be a parameter, a result and a local variable. It cannot be an element of a slice, a map, an array, a pointer or a struct, and the type cannot have `...`.

**Variables around a function literal.** Lean has no variable that two functions share, so a function literal has the *value* of each variable that it uses from the code around it, at the time that the literal is made. This is the same as Go if nothing changes the variable while the literal can still run. go2lean rejects a function literal in these cases, with an error that names the variable:

- the literal changes a variable of the code around it (`n++` of a counter, or `a[i] = v`): Go shares the variable, and the model does not. Return the new value from the function, or write the loop in the function;
- the code changes a variable that the literal uses, after the literal is made: later in the text, or in the same loop. This includes a recursive function literal (`var f func(int) int; f = func … f(…)`), because `f` is assigned after the literal that uses it;
- the literal writes one of its own parameters that is a slice, a map or a pointer, or returns a slice, a map or a pointer that it did not make: the memory would be shared with the code around it, as in "Shared memory" above;
- the literal uses a loop variable in a module with Go before 1.22 (in Go 1.22 and later, each iteration has its own variable, so the literal can use it).

A function value never writes its arguments in the model, so a named function that writes a slice parameter is rejected as a value.

**sort.Slice.** `sort.Slice(a, less)` calls `less(i, j)` with two indexes, and `less` reads the slice that the sort changes. The model sorts with a function of two *elements*, so the translator permits only a `less` that reads the slice as `a[i]` and `a[j]` and uses `i` and `j` for nothing else (not `len(a)`, not another slice `b[i]`, not `a[i+1]`). Then `less(i, j)` is a function of the elements `a[i]` and `a[j]`, and `a[i]` becomes the first element in the Lean function. `less` must be a function literal in the call.

**sort.Sort and sort.Stable.** `sort.Interface` is an interface of another package. So `sort.Sort` and `sort.Stable` take one form only: a named slice type `T` of the package, with the three methods with a value receiver in the standard form, and the call `sort.Sort(T(x))` with a slice variable `x`:

```go
type byAge []Person

func (a byAge) Len() int           { return len(a) }
func (a byAge) Swap(i, j int)      { a[i], a[j] = a[j], a[i] }
func (a byAge) Less(i, j int) bool { return a[i].Age < a[j].Age }

sort.Sort(byAge(people))
```

`Len` must be `return len(a)` and `Swap` must swap the two elements (the indexes can be in either order). Then the sort is a sort of the elements, and the call is the model of `sort.Slice` with the body of `Less` as the less function. `Less` has the same rule as the less function of `sort.Slice`: it reads the slice only as `a[i]` and `a[j]`, and uses `i` and `j` for nothing else. The type and its methods are translated as for any named type (see "Named types"), so the code can also use the type and call its methods. `sort.Reverse`, `sort.IntSlice` and `sort.StringSlice`, a struct that implements `sort.Interface`, a pointer receiver, and an argument that is not a variable are errors. The call writes `x`, as `sort.Slice` does. See `examples/funcs`.

**The models.**

- A model panics if a call of the function value panics, and a spec needs `(f x).Returns` for each argument that Go can use. The sort models call `less` on each pair of elements; Go calls it on some pairs, so a spec that shows that no call panics is sufficient.
- The sort functions give a permutation of the slice. If `less` is a strict weak order (`Std.IsSWO`: asymmetric, and "not less" is transitive), the result is sorted: no element is less than an element before it. `sort.SliceStable` and `slices.SortStableFunc` also keep the order of equal elements. `sort.Slice` and `slices.SortFunc` give a sorted permutation, but the order of equal elements is not known to the proofs. The model is a stable sort. Go's sort is insertion sort for at most 12 elements, which is stable, so `run-diff` agrees with the model on small inputs; for more elements with equal elements, Go can give another order.
- `sort.Search(n, f)` is the binary search of Go, with its probes, so the result is the same as Go's also for an `f` that is not false and then true. If `f` is false and then true on 0 to `n - 1`, the result is the first index where `f` is true, or `n`.
- `slices.IndexFunc` and `slices.ContainsFunc` give the first index where `f` is true, or -1. `slices.DeleteFunc` calls the function on each element and gives the elements where it is false. Like `slices.Delete` it moves elements in the memory of its argument, so the caller must write `v = slices.DeleteFunc(v, f)` with a local variable `v`, not a slice parameter.

- The `strings` functions that take a function of a rune read the runes of the string as `for i, c := range s` does: a byte that is not valid UTF-8 is the rune U+FFFD, one byte wide. `strings.IndexFunc` gives the byte index of the first rune where the function is true, or -1, and stops there. `strings.LastIndexFunc` reads from the end with `utf8.DecodeLastRuneInString`; for a string that is not valid UTF-8 the runes can be different from those of `range` (`Strings.lastRunes`). `strings.TrimLeftFunc` removes the runes where the function is true from the start, `strings.TrimRightFunc` from the end, and `strings.TrimFunc` both. `strings.Map` calls the mapping on each rune and drops the runes with a negative value; a value that is not a rune gives U+FFFD. `strings.FieldsFunc` splits at the runes where the function is true and gives no empty field. The spec of each needs `∀ c, (f c).Returns` (in a contract: `forall c rune :: returns(f(c))`) for the function that it calls; the function of a literal that has no division, no index and no call that can panic returns for each rune, and `go_verify` proves it. `strings.Map` also needs `4 * len(s) < 2^63`, because the model panics for a longer result (Go runs out of memory first).

A contract can call a function parameter. See [contracts.md](contracts.md). See `examples/funcs` and `examples/strfuncs`.

**What a proof cannot use.** A contract cannot say what a function that is a result gives, so the proof of the code that calls `Adder(3)(x)` sees only that a value is given (a call of a function that a call gave has no spec). The same is true of the result of a function literal that is called where it is made: the postcondition of the enclosing function cannot use what the literal returns. Put the code in a function with a contract, and call it.

## Named types

A type declaration `type T U` is translated when `U` is a basic type, a slice, an array or a map: `type ID string`, `type Kind uint8`, `type IDs []string`, `type M map[string]int`, `type Grid [3]int`. In Lean the type is an abbreviation (`abbrev ID := GoString`), so a value of the type has the operations, the comparisons and the zero value of its underlying type. The type has no instance of its own: the model does not keep `ID` and `string` apart, and the translator checks the types of Go.

- **Methods** have the name `T.M` and the receiver as the first parameter. A method with a value receiver of a slice or map type that writes the slice or the map returns it, as a function does, and the caller takes it back (`func (c Counts) Inc(k string) { c[k]++ }`). A method with a pointer receiver works as for a struct: `p := new(Total); p.Add(3)`. A method on a variable (`var t Total; t.Add(3)`) takes the address of the variable and is an error, as for a struct. The name of a method that starts with a lower case letter has a prime in Lean (`ID.get'`), so that it is not read as an operation of the library (`x.get i`).
- **Conversions** between the type and its underlying type (`ID(s)`, `string(id)`, `Kind(i)`, `int(k)`, `IDs(a)`) are the conversions of Go: the same value, and for integers the value modulo 2^n.
- **Constants** of the type, such as `const (Red Color = iota; Green; Blue)`, are folded where they are used, as other constants are, and `switch c { case Red: … }` and `c == Blue` are comparisons of integers.
- **Contracts** use the type as its underlying type: `len(s)`, `s[i]`, `m[k]`, `int(c)`, and the constants.
- In `any`, a named type is a case of its own, so `any(Red)` is not `any(uint8(0))` (see "Any and type assertions").
- A struct field can have the type, and `any` and the interfaces of the package cannot be in a struct or in a named type (see below).

A named type of a function, a pointer or a channel, and a generic named type (`type List[T any] []T`) are errors. A value of a named type that is not a struct is not an `error`, even if it has an `Error` method (`type MyErr string`): the error types are the structs. For the same reason a value of such a type cannot be a value of an interface of the package: the sum type of an interface has a case for each struct.

## Nil

`nil` is the zero value of a pointer (`none`), a map (the nil map, with `m == nil`), an error (`none`), an interface of the package (`I.nil`) and `any` (`GoAny.nil`). `x == nil` and `x != nil` work for each of these. A nil slice is an empty slice in the model, and a nil function value is a function that panics when it is called, as in Go. The model does not have a nil slice that is different from an empty slice, and it has no nil function value that a program can tell from another, so `s == nil` for a slice and `f == nil` for a function value are errors (#61). A nil `*T` in an `error` is still an error (see "Errors"), and a nil channel is an error too.

## Any and type assertions

`any` (and `interface{}`) is a closed sum type, `GoAny`, that go2lean makes for the package: a case for each basic type (`int` and `int64` are two cases), for each struct type of the package that is not an error type, for each named type of the package that is not a struct, and for an error (`err`); and nil. A value of an error type of the package is an `err`, as it is in an `error`. So a value goes into an `any` from a basic type, a struct, a named type and an `error`, as an argument, a result, an assignment, a slice element (`[]any{1, "a", nil}`) or `any(x)`. A nil `error` makes a nil `any`, as in Go.

| Construct | Notes |
|---|---|
| `x.(T)` on an `any` | `T` is a basic type, a struct of the package, a named type of the package, `error`, or an error type of the package (`CodeErr` or `*CodeErr`). It panics if the dynamic type is not `T`. |
| `v, ok := x.(T)` on an `any` | The zero value of `T` and false if the dynamic type is not `T`. |
| `switch v := x.(type)` on an `any` | The cases are `nil`, the types above, and `default`. A case with more than one type gives `v` the type of `x`. The cases run in order. |
| `err.(T)`, `v, ok := err.(T)` and `switch e := err.(type)` on an `error` | `T` is an error type of the package (`CodeErr` or `*CodeErr`), and `nil` is a case. A type assertion does not unwrap: it tests the error itself, so `errors.As` is the call that walks the chain. |
| `x == nil`, `x != nil` | |

An assertion to a type that `GoAny` has no case for (a pointer to a struct that is not an error, a slice, a map, a function, an interface such as `fmt.Stringer`) is an error, and so is a value of such a type in an `any`. `==` between two `any` values is an error, and so is `any` or an interface of the package in a struct field or a named type: the sum type has a case for each struct, so it cannot be a part of a struct. The panic message of a failed assertion is "interface conversion", not the text of Go.

A contract can use `x == nil` and `x != nil` on an `any`.

## Maps

The model of a map is a list of its entries, with no key two times (`lean/Go2Lean/Map.lean`). Contracts use `m[k]` (the value, or the zero value), `has(m, k)`, `len(m)` and `m != nil`.

`for k, v := range m` reads the entries in the order `GoMap.order`, a permutation of the entries that the proofs do not know: its only property is that it is a permutation (`order_perm`). So a proof of a function with `range` over a map holds for each order, as Go requires. The loop must not change the map. The differential test runs the Lean model with the order of the entries, and Go with its random order, so a function whose result depends on the order shows as a difference.

## Strings

A string is a sequence of bytes that cannot change (`lean/Go2Lean/Str.lean`). `len(s)` is the number of bytes, and `s[i]` is a byte (`uint8`). A literal is its UTF-8 bytes. `for i, r := range s` decodes the UTF-8 runes as Go does: a byte that does not start a valid encoding gives U+FFFD. `s[i:j]`, `string(p)` and `[]byte(s)` are supported (see the first table). `[]rune(s)` gives the runes of `range s`; `string(runes)` and `string(r)` encode each rune in UTF-8, as Go does, with U+FFFD for a value that is not a valid rune. `string(x)` for an integer `x` that is not a rune is rejected: write `string(rune(x))`.

`a + b` makes a new string; it panics if the length gets to 2^63, where Go runs out of memory. The functions of `strings` and `strconv` in the first table have Lean models (`lean/Go2Lean/Strings.lean` and `lean/Go2Lean/StringsMore.lean`), as `sort.Ints` has. Each model computes what Go computes, with these limits:

- `strconv.ParseUint` and `strconv.ParseInt` take each base. Base 0 reads a prefix (`0x`, `0o`, `0b`, or `0` for octal) and permits `_` between digits, as Go does; another base that is not from 2 to 36 gives an error. `strconv.FormatInt` and `strconv.FormatUint` panic for a base that is not from 2 to 36, as Go does.
- `strings.ToUpper` is exact for an ASCII string; for another string the model does not know the text (`toUpperText`). `strings.EqualFold` is exact for two ASCII strings; for other strings the model compares the runes one by one with `foldRune`, an `opaque` function: two runes are equal under case folding if and only if they have the same `foldRune`. So it is sound, but a proof cannot use the case folding of a rune that is not ASCII.
- The model does not know the text of `strconv.Quote(s)` (`quoteText`).
- `strings.Replace` and `strings.ReplaceAll` panic when the length of the result gets to 2^63, where Go runs out of memory. The spec needs one of: `(len(s) + 1) * (len(new) + 1) < 2^63`; `len(s)` and `len(new)` less than 2^31; or a `new` that is not longer than a non-empty `old`. `strings.Repeat` panics for a negative count and when the length of the result is more than the largest `int`, as Go does; the spec needs `len(s) * count < 2^63`, or `len(s)` and `count` less than 2^31. `strings.SplitN` panics when it gets 2^63 parts, as `strings.Split` does. `string(runes)` panics when the length gets to 2^63.
- `strings.Fields` removes the white space runes of `unicode.IsSpace`, as `strings.TrimSpace` does. `strings.Trim`, `strings.TrimLeft` and `strings.TrimRight` read the cutset as runes, with U+FFFD for each byte that is not valid UTF-8, as Go does.
- `strconv.ParseInt` copies the code of Go, also for a bit size of 1: `strconv.ParseInt("-5", 10, 1)` gives -1 and a nil error in Go 1.27, and in the model. Its spec (`Strconv.parseIntWith_spec`) is for a bit size from 2 to 64, or 0.
- `strings.TrimSpace` removes the runes for which `unicode.IsSpace` is true: the six ASCII spaces, U+0085, U+00A0, U+1680, U+2000 to U+200A, U+2028, U+2029, U+202F, U+205F and U+3000.
- `strings.ToLower` is exact for an ASCII string. For a string with a byte of 0x80 or more, the model does not know the text (`toLowerText`, an `opaque` function): Go maps each rune with `unicode.ToLower`, and puts U+FFFD in place of each byte that is not valid UTF-8.
- `strings.Split` panics when it gets 2^63 parts, as Go does, so a contract needs a limit on `len(s)`, such as `len(s) < 1000000000000`. `strings.Join` panics when the length of the result is more than the largest `int`, as Go does; its spec needs `(len(sep) + 1) * len(elems)` plus the lengths of the elements to be less than 2^63.

A contract can call the `bytes` functions of the first table other than `IndexByte`, `Join` and `Repeat`, with `[]byte` arguments. A contract can call `strings.Split`, `strings.HasPrefix`, `strings.HasSuffix`, `strings.Index`, `strings.Contains`, `strings.TrimPrefix`, `strings.TrimSuffix`, `strings.TrimSpace`, `strings.ToLower`, `strings.ToUpper`, `strings.EqualFold`, `strings.Trim`, `strings.TrimLeft`, `strings.TrimRight`, `strings.Fields`, `strings.ReplaceAll`, `strings.LastIndex`, `strings.Count` and `strconv.Quote`, and use `decimal(s)` (see [contracts.md](contracts.md)). See `examples/port`, `examples/probe` and `examples/httpget`, copies of code from Kit, and `examples/text`, `examples/textmore` and `examples/textbytes`.

## Errors

An `error` value is nil or a value that `errors.New`, `fmt.Errorf`, `errors.Join`, a `strconv` function or an error type of the package made (`Err` in `lean/Go2Lean/Str.lean`). The model keeps the errors that each error wraps, and the identity of each sentinel. The model does not know the text of `fmt.Errorf`, `fmt.Sprintf` and `fmt.Sprint`: each is an unknown function of the format and the arguments (three different functions, because `fmt.Errorf` reads `%w` and `fmt.Sprintf` does not). A `strconv` error has the text of Go, but the part from `strconv.Quote(s)` is not known.

- **Sentinels.** A package-level `var ErrX = errors.New("…")` that no function changes is a sentinel. Its identity is its full Lean name, such as `Examples.Errs.ErrNotFound`, so no other error is equal to it. These sentinels of the standard library have a model: `strconv.ErrSyntax` and `strconv.ErrRange` (a `strconv` error wraps one of them, as in Go), `io.EOF`, `io.ErrUnexpectedEOF`, `io.ErrShortWrite`, `io.ErrShortBuffer`, `io.ErrNoProgress` and `io.ErrClosedPipe`, and `fs.ErrInvalid`, `fs.ErrPermission`, `fs.ErrExist`, `fs.ErrNotExist` and `fs.ErrClosed`, with the same variables of `os` (`os.ErrNotExist` is `fs.ErrNotExist`, so they have one identity). Each other call of `errors.New` makes a new error, which is equal to no other error.
- **Comparisons.** `err == nil`, `err != nil`, and `err == ErrX` or `err != ErrX` for a sentinel `ErrX` (`Err.isSentinel`: `err` is the sentinel, not an error that wraps it). Go compares other errors by pointer, which the model does not have, so the translator rejects them, and `==` on structs with an `error` field.
- **`fmt.Errorf` with `%w`.** With one `%w`, the error wraps the argument (`errorfW`), and `errors.Unwrap` gives it. With two or more, it wraps the arguments that are not nil (`errorfWs`), and `errors.Unwrap` gives nil, as in Go. The argument of a `%w` must be an error.
- **`errors.Is(err, target)`.** The target must be nil, a sentinel of the package, or a sentinel of the standard library in the list above. The model looks for the sentinel in `err` and in the errors that it wraps, depth first, as Go does (`Err.hasId`). With these targets the model is exact.
- **`errors.As(err, &v)`.** `v` must be a local variable of an error type of the package (`var ke KeyError`), a pointer to one (`var pe *PtrError`), or `*strconv.NumError`. The model finds the first value of that type in `err` and the errors that it wraps, and writes it to `v`. A `T` target finds a `T`, and a `*T` target finds a `*T`, not the other: they are two types in Go. For a pointer target, see "Pointers as errors" below. The call must be the condition of an `if` (or `!` of it), the value of an assignment, a statement, or the value of a `return`, because it writes `v`.
- **`errors.Unwrap(err)`** and **`errors.Join(errs...)`**. `errors.Join` gives nil if each error is nil.
- **Error types of the package.** A struct type of the package with an `Error() string` method on a value receiver or on a pointer receiver. Its fields must be integers, `bool`, `string` or `error`. An `Unwrap() error` method is permitted (on a value receiver or on a pointer receiver); `Is`, `As` and `Unwrap() []error` methods are not. The `Error` and `Unwrap` methods must not have `//lean:may_panic` and must not write their receiver: the model reads them as values, so their proofs that they do not panic are necessary (with a pointer receiver, the contract needs `//lean:requires e != nil`). A value of the type can be an `error` (a return, an assignment, an argument), and `fmt` prints the text of its `Error` method.
- **Pointers as errors.** The usual form in Go is a pointer receiver, and `return &MyErr{…}`. A pointer is a value with one owner in the model (see "Pointers"), so the translator permits a `*T` as an `error` only as `&T{…}`: a variable could be a second name for the value, and a nil `*T` in an `error` is not a nil `error`. The target of `errors.As` is `var pe *T` and `&pe`. In Go, `pe` then points to the value that the error holds, and in the model it is a copy; so the translator permits only the uses of `pe` that cannot tell the difference: `pe == nil`, `pe != nil`, a read of a field, a call of a method that does not write its receiver, and an assignment to `pe`. A write through `pe` (`pe.Code = 1`, `pe.Code++`), `&pe.Code` and a copy of `pe` are rejected.
- **`*strconv.NumError`.** A `strconv` function that parses gives a `*strconv.NumError` with `Func` (such as "Atoi"), `Num` (the input) and `Err` (`strconv.ErrSyntax`, `strconv.ErrRange`, or another error), as Go does. `errors.As(err, &ne)` with `var ne *strconv.NumError` finds it, also in an error that wraps it. The code can read `ne.Func`, `ne.Num` and `ne.Err`. The methods of `ne` (`ne.Error()`, `ne.Unwrap()`) are not modelled: use `err.Error()` and `ne.Err`.

A contract can use `err == nil`, `err != nil`, `err == ErrX`, and `errors.Is(err, ErrX)` (see [contracts.md](contracts.md)). See `examples/errs`.

The arguments of `fmt.Errorf`, `fmt.Sprintf` and `fmt.Sprint` must have a basic type (an integer type, `string` or `bool`, not a named type, which can have a `String` method) or be an `error` (or a value of an error type of the package). The model gives each argument as its Go type and its value, so the same arguments give the same text, as in Go. An `error` argument of `fmt.Errorf` or `fmt.Sprintf` needs a constant format with one verb for each argument, and the verb of the error must be `%v`, `%s` or `%q` (or `%w` in `fmt.Errorf`), with no `#` flag. Other verbs (`%T`, `%d`, `%#v`) and an extra argument print the dynamic type of the error, which the model does not have. No `args...`.

## Loops

In `//lean:invariant` of a `range` loop, `iterations()` is the number of iterations that are done.

A `return` in the body of a loop becomes `ret := some v` and `break` in the model, and the function returns `v` after the loop. The translator adds to each loop invariant that a value in `ret` satisfies the contract (`//lean:ensures`), so the proof of the return is at the `return`. This needs a function with no `defer` that writes no slice parameter; in other functions the invariant cannot name the value, so set a variable, `break`, and return after the loop (see `DigitSum` in `examples/parse`).

## Input, output, exit and mutexes

These models are in `lean/Go2Lean/Sys.lean`.

- **Output is an effect that a proof does not depend on.** `fmt.Println`, `fmt.Fprintf`, `log.Printf`, `w.Write(p)` and `io.Copy` do nothing in the model, as the model of `fmt.Sprintf` does not know the text. The arguments are still evaluated (they can panic). An argument can be of any type that the translator knows; `args...` is one opaque argument. The call must be a statement, or `_, _ = call`: the count and the error that Go gives are not in the model, so `n, err := fmt.Fprintf(…)` is an error.
- **Writers and readers.** The type `io.Writer` is an opaque `Go2Lean.Writer`, and `io.Reader` is `Go2Lean.Reader`. A value of them comes from a parameter, or from `os.Stdout`, `os.Stderr` and `os.Stdin` (`*os.File`, which is never nil in the model). A `strings.Builder` or a `bytes.Buffer` is a writer only as the first argument of `fmt.Fprint*` (see "Strings.Builder and bytes.Buffer"). A value of another type (a `bytes.Buffer`, or a type of the package with a `Write` method) as an `io.Writer` is an error: its `Write` method would run in Go. `w == nil`, `os.Stdout == nil` and the zero value of an `io.Writer` are errors.
- **Exit.** `os.Exit(code)` and `log.Fatal*` stop the model with `GoError.exit`: no deferred call runs, as in Go. A function that can reach one needs `//lean:may_panic`; then its postcondition is true if it returns. A new keyword was not needed, because an exit is not a normal return, as a panic is not.
- **Inputs.** `os.Getenv(key)` is `envText key`, `flag.String(name, …)` is a pointer to `flagText name`, and `flag.Int` and `flag.Bool` are the same with `flagNumber` and `flagSwitch`. They are `opaque` functions of the key or the name, so a proof cannot use a value, and the model gives the same value for the same name. This is true if the program does not change its environment or flags (there is no model of `os.Setenv`). `time.Now()` is a value of the opaque type `Time` that has no operation (`==` on a `time.Time` is an error: see "Time"), so no proof can use it.
- **Mutexes.** `sync.Mutex` and `sync.RWMutex` have no state. `Lock`, `Unlock`, `RLock` and `RUnlock` do nothing, with `defer` too (the receiver is evaluated at the `defer`). Then a proof does not find a second `Lock` of a locked mutex (a deadlock) or an `Unlock` of an unlocked one. This is the usual case for a type that has a mutex so that other goroutines can use it, while the function that is verified runs in one goroutine; use `//lean:system` to find a deadlock between goroutines. An embedded mutex (`c.Lock()` on a struct with `sync.Mutex` in it), `TryLock` and `sync.Once.Do` are errors. A mutex that is copied is a vet error in Go, and in the model it has no state.

## Strings.Builder and bytes.Buffer

These models are in `lean/Go2Lean/State.lean`. A `strings.Builder` and a `bytes.Buffer` hold the bytes written so far. A method that writes them gives the new value after its results, as a function that writes a slice parameter does, and the caller takes it back: `b.WriteString(s)` is `let r ← Std.builderWriteString b s; b := r.2.2`. So these calls are in-out calls, and the rules of "Shared memory" and "Pointers" apply.

- **Forms.** `var b strings.Builder`, `b := &bytes.Buffer{}`, `new(bytes.Buffer)`, `bytes.NewBufferString(s)`, a `*strings.Builder` or `*bytes.Buffer` parameter (a function that writes it returns it, as for any pointer), and a field of a struct (`s.buf.WriteString(x)`, also behind a pointer). A call that writes must be a statement, or the value of an assignment (`n, err := b.WriteString(s)`, `_, _ = …`): not a part of an expression.
- **Results.** The error of each write method is always nil in Go, and `n` is the number of bytes. The model panics when the length gets to 2^63 (as `append` does), so each spec has the bound as a precondition. `Grow(n)` panics for a negative `n` and for 1 TiB or more (Go panics or runs out of memory).
- **Output to a buffer.** `fmt.Fprint(&b, …)`, `Fprintln` and `Fprintf` with a `*strings.Builder` or `*bytes.Buffer` (or `&b` of a variable) write the text of `fmt.Sprintf` (`sprintfText format args`, which the model does not know), so a proof knows the old bytes and that the new bytes come after them. Their results are the count and a nil error. A buffer or builder in any other place where an `io.Writer` is wanted (an argument of `io.Copy`, or of a function with an `io.Writer` parameter) is an error: the effect on the buffer would be lost.
- **Bytes().** The slice shares memory with the buffer in Go. The model gives a copy, so the rules of a slice expression apply: `b.Bytes()` is an error in a function that writes a slice (a write of a buffer counts), and as a return of the function, unless `b` is a local variable that holds a new buffer (`var b bytes.Buffer`, `b := &bytes.Buffer{}`) and the call is the value of the `return`.
- **Copies.** A copy of a `strings.Builder` or `bytes.Buffer` value (`c := b`, a call `f(b)`, a return of `b`) is an error: Go panics at the next write of a copied builder, and a copied buffer shares its bytes. Use a pointer.
- **Contracts.** `b.Len()` and `b.String()` can be used in a contract (a nil pointer reads as an empty buffer: guard it with `b != nil`). The loop invariants of a function that builds a string say the length so far.
- **Not modelled.** The read methods of a buffer (`Read`, `ReadByte`, `Next`, `ReadString`, `WriteTo`, `Truncate`, `Cap`), `bytes.NewBuffer`, and the embedding of a buffer in a struct (a promoted method). A buffer has no read offset in the model, so all its bytes are unread.

## Atomics and sync.Map

These models are in `lean/Go2Lean/Sync.lean`. With one goroutine an atomic operation is a plain operation, so `atomic.Int64` (and `Int32`, `Uint64`, `Uint32`, `Bool`) have the Lean type of their value, and a method that changes it gives the new value after its results, as a method of `strings.Builder` does (an in-out call). A call that changes the value must be a statement or the value of an assignment, not a part of an expression. `c.Load()` is a plain read, and a contract can use it.

- **Forms.** A local variable (`var c atomic.Int64`), a field of a struct (`c.n.Add(1)`, also behind a pointer), and the functions `atomic.AddInt64(&x, d)`, `LoadInt64`, `StoreInt64`, `SwapInt64`, `CompareAndSwapInt64` (also for `Int32`, `Uint32`, `Uint64`) with `&x` of a variable or a field as the first argument. `Add` wraps around as in Go.
- **Not modelled.** A `*atomic.Int64` (a pointer to an atomic), a pointer argument that is not `&x` (`atomic.AddInt64(p, 1)`), `atomic.Value`, `atomic.Pointer`, `atomic.Uintptr`, `And` and `Or`, and a package-level atomic variable (a package-level variable that changes is an error, see #61).
- **sync.Map.** A `sync.Map` is a map from a key to an `any`, and it is never nil: `var m sync.Map` works. `Load` gives the value and whether it was there; `Store`, `LoadOrStore`, `LoadAndDelete` and `Delete` give the new map after their results. The key must have a basic type that is not a float and not a named type (`string`, an integer type, `bool`): the model holds the dynamic type, so `m.Store(1, …)` and `m.Store(int64(1), …)` are two keys, as in Go. A key of type `any` or a named type, `Range`, `Swap`, `CompareAndSwap`, `CompareAndDelete`, `Clear` and a `*sync.Map` are errors. The values are `any`, so a proof needs `v.(int)` to be safe: the spec of `Load` and `Store` shows what a key holds.

## Net/url and regexp

These models are in `lean/Go2Lean/Url.lean` and `lean/Go2Lean/Regexp.lean`. A `url.URL` is a Lean structure with the fields of Go (`Scheme`, `Opaque`, `User`, `Host`, `Path`, `RawPath`, `OmitHost`, `ForceQuery`, `RawQuery`, `Fragment`, `RawFragment`); `url.Parse` gives a `*url.URL` (a pointer with one owner) and an error. A field can be read and written through the pointer. `u.Query()`, `url.Values` and `url.ParseQuery` are not modelled (a `map[string][]string` is a map of slices, which the translator rejects), nor are `ResolveReference`, `JoinPath`, `Redacted`, `Query().Get` and the marshal methods.

A `*regexp.Regexp` is the pattern and its syntax tree, a value with one owner. The syntax that the model knows: literals, `.`, classes with ranges, `^` and `\d \D \w \W \s \S`, `^`, `$`, `\A`, `\z`, `\b`, `\B`, groups (`(…)`, `(?:…)`, `(?P<name>…)`, `(?<name>…)`), `|`, and `* + ? {n} {n,} {n,m}` with their lazy forms. A constant pattern with another syntax (`(?i)`, `\p{L}`, `\x41`, `[[:alpha:]]`, `\Q…\E`) is an error; a pattern that is not a constant gets a compile error from the model, which Go may not give (see `docs/trust.md`). `Find…` gives an empty slice, not a nil slice, when there is no match (the model has no nil slice: `m == nil` is an error, use `len(m) == 0`). `FindAll`, `FindStringSubmatch` and the other methods of bytes (`Match`, `Find`, `ReplaceAll`), `Split`, `SubexpNames`, `Longest` and the `Func` forms are not modelled.

## Floats

The models are in `lean/Go2Lean/Float.lean`. `float64` is the Lean `Float` and `float32` is `Float32`, so the compiled model computes with IEEE 754 numbers, as Go does, and `go2lean run-diff` compares float results bit for bit (all NaNs are the same). In the kernel a `Float` operation is opaque, so a proof knows no value and no order of a float. What a proof shows is that the function does not panic (a float operation never panics: `x / 0` is an infinity or NaN), and the values that are not floats (an `int`, a `bool` or a `string` that the function gives).

- **Operations.** `+ - * /` and `-x`; `==` and `!=` as Go has them (NaN is not equal to itself; `0 == -0`); `<`, `<=`, `>`, `>=`. A float constant is the float with the same bits (`Float.ofBits`), rounded to the type as Go does.
- **Conversions.** An integer to a float rounds to the nearest (`Int64.toFloat`, `UInt64.toFloat`), and a float to `float32` and back are exact in the model as in Go. A float to an integer truncates toward zero (`floatToInt`). For NaN and for a value that the integer type cannot hold, Go gives a value that depends on the machine; the model gives the value of `amd64` (the least `int64`, and for a smaller type the low bits of it). A float to `uint64`, `uint` or `uintptr` is an error: Go uses another instruction for them. On a machine where Go fuses `x*y + z` (arm64, ppc64, s390x), a result can differ in the last bit from the model: Go does not fuse on `amd64`.
- **Library.** `math.Abs`, `Floor`, `Ceil`, `Sqrt`, `IsNaN`, `IsInf(f, sign)`, `Inf(sign)` and `NaN()` are the Lean `Float` functions. `strconv.FormatFloat(f, fmt, prec, bitSize)` gives `formatFloatText f fmt prec bitSize` (an `opaque` text, as for `fmt.Sprintf`) and panics if `bitSize` is not 32 or 64. `strconv.ParseFloat(s, bitSize)` gives `parseFloatValue s bitSize` and `parseFloatError s bitSize`: `opaque` functions of the string and the size, so the same string gives the same result and a proof knows nothing else. `run-diff` cannot compare them with Go. The other `math` functions (`Pow`, `Log`, `Max`, `Min`, `Trunc`, `Round`, …) have no model.
- **Contracts.** A float cannot be used in a contract (an error that says so): Lean's `=` on a `Float` is not the `==` of Go, and a proof knows no value. State what a function does with `math.IsNaN` and the like in the code, and write contracts about its other results.
- **Errors.** A struct, an array or a type argument with a float is not comparable with `==` in the model (an error: Lean has no `DecidableEq` for `Float`, and `NaN != NaN` in Go); a map with float keys, `min` and `max` of floats, `%` (Go has no `%` on floats), the sorts and the order functions of `slices`, `cmp` and `sort` on floats, and a conversion to `uint64` are errors.
- **fmt.** A float argument of `fmt.Sprintf` and the like is `fmtArg "float64" x` (its text is the bits of `x`, so two different floats are two different arguments).

## Time

The models are in `lean/Go2Lean/Time.lean` (and `Sys.lean`). A `time.Duration` is `Int64` (an `abbrev`), so the constants (`time.Second`, `30 * time.Second`, `time.Duration(n) * time.Millisecond`), the arithmetic and the comparisons are those of `int64`, with wrap-around as in Go. `d.Seconds()`, `d.Minutes()` and `d.Hours()` do the same float operations as the Go source, so `run-diff` agrees bit for bit. `d.String()` is an `opaque` text.

A `time.Time` is an instant in nanoseconds since the Unix epoch (`Time.ns`); the zero `Time` is January 1, year 1. `Add`, `Sub`, `Before`, `After`, `Equal`, `IsZero`, `Unix`, `UnixMilli` and `UnixNano` are exact: `Sub` stays at the limits of `Duration`, as in Go. The model has no location, no monotonic clock reading and no calendar: `Format`, `Date`, `Year`, `Truncate`, `Round` and the others have no model, and `==` on a `time.Time` (or on a struct with one) is an error, because Go compares the location and the clock reading too: use `Equal`.

- **Range.** The model holds the instants less than 2^62 seconds from the epoch (Go holds 2^63). `time.Unix(sec, nsec)` panics outside it, so a proof about it needs the bound, and `Add` stays at the limit. Nothing a program does with real dates reaches the limit.
- **The clock.** `time.Now()` gives a value that the model does not know: the spec of `Std.timeNow` says nothing of it, so a proof cannot tell two calls apart or relate them (for example, it cannot show that `time.Since(start)` is not negative). `time.Since`, `time.Until` and `time.Sleep` are the same. A function that measures time is verified for what it does with the values.

## Pointers

A pointer `*T` is a value with one owner in the model (`Option T`), like a box in Rust. A linked list or a tree is a nested value. A method with a pointer receiver, or a function that writes through a pointer parameter, returns the final value, and the caller takes it back.

The translator rejects the code where two pointers to the same value can both be used:

- in a function that writes through a pointer, a copy of a pointer (other than a move, such as `l.head = &Node{Next: l.head}` or `l.head = l.head.Next`),
- a return of a pointer that is not new (new: `&T{…}`, `new(T)`, `nil`, a call result, or a local variable that holds only such values),
- the same pointer two times in one call,
- the address of a variable (`&x`), and a comparison of two pointers (the model has no pointer identity).

A function that only reads can copy pointers, for example to walk a list. A cycle cannot be built.

## Standard library packages from their source

`std/` has copies of the Go source of `unicode/utf8`, `unicode` and `math/bits` from Go 1.27.4, with `//lean:` contracts. go2lean translates each one with the root `Go2Lean`, to `lean/Go2Lean/Gen/`, and the proofs are in `lean/Go2Lean/Proofs/`. A call of one of these packages from your code is a call of the translation, and its proof uses the proved contract, as for a package of your program. A Go test in each copy checks that it gives the same results as the standard library; the differential test runs each translation in Lean.

- `unicode/utf8`: the code is not changed. The contracts: no function panics, the size of a decoded rune is from 0 to 4 and not more than the input, and `RuneLen` and `ValidRune` are exact.
- `unicode`: the functions in the first table, and the tables that they use. The changes, so that go2lean can translate it: a table is a `RangeTable` value and not a pointer, `lookupCaseRange` gives an index, `IsPrint` calls `is` for each table, and `CaseRange.Delta` is an array type with no name. The tables are of Unicode 17.0.0 (Go 1.27.4). With a Go of the same Unicode version, the Go test checks each rune from -1 to `MaxRune + 1`; with another version, it checks Latin-1. The contracts: no function panics, and the predicates and `ToUpper` and `ToLower` are exact for ASCII (`IsSpace` and `IsDigit` for Latin-1). The kernel checks the facts about the tables that the proofs need: no stride is 0, and each entry of `CaseRanges` has 3 deltas.
- `math/bits`: the code is not changed; the tables are arrays, and `Div`, `Div32`, `Div64`, `Rem`, `Rem32` and `Rem64` are not in the copy. The contracts: no function panics, and the results are in range (for example `Len64` from 0 to 64, `TrailingZeros64(0)` is 64, a carry or a borrow is 0 or 1). `Add32` requires a carry of 0 or 1, as its documentation says.

The other functions of these packages have no model yet.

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
| Error types of other packages other than `*strconv.NumError` (such as `*os.PathError`), a `*T` as an `error` that is not `&T{…}`, `errors.As` with a target of an interface type, a target of `errors.Is` that is not a sentinel, error types with `Is`, `As` or `Unwrap() []error` methods | #40 |
| The read methods of `bytes.Buffer` (`Read`, `ReadByte`, `Next`, `ReadString`), `bytes.NewBuffer`, `bytes.NewReader`, `strings.NewReader`, `io.Reader` of a buffer, and the `bytes` functions that are not in the first table | #60 |
| `math` functions other than `Abs`, `Floor`, `Ceil`, `Sqrt`, `IsNaN`, `IsInf`, `Inf` and `NaN`, a float to `uint64`, `==` on a struct with a float, `time.Date`, `Format`, `Parse`, `Round`, `time.After`, `time.Timer`, locations and calendar fields of `time.Time` | #60 |
| `os.Open`, `os.Create`, `sync.Once.Do`, `flag.Args` and the other `flag` functions, the results of `fmt.Fprintf` and the other functions that write | #59 |
| `strings.Map`, `strings.FieldsFunc`, `strings.IndexFunc`, `strings.TrimFunc`, `sort.Sort` (an interface of another package), and a function value in a slice, a map, a struct or a pointer | #45 |
| A list of the library calls of a package that have no model | #46 |
| Shared memory that more than one owner writes (a doubly linked list, a graph), `recover` | not in an issue yet |
| Interfaces of other packages, embedded structs, constraints other than `any`, `comparable` and `cmp.Ordered`, the other packages of the standard library | not in an issue yet |
| The other functions of `unicode` (such as `IsPunct` and `SimpleFold`), `math/bits` (`Div` and `Rem`) and `path` (`Match`) | not in an issue yet |
| `select`, `context`, shared memory between goroutines, `//lean:always` safety properties | not in an issue yet |
| Liveness of programs that do not terminate (fairness, general `eventually` and `leads_to` contracts) | not in an issue yet |
| Recursion, labels, `goto`, `fallthrough` | not in an issue yet |
| Package-level variables that a function changes, `s == nil` for a slice, `f == nil` for a function value | #61 |
| Generic named types and named types of functions, pointers and channels, named types that are error types, `any` or an interface of the package in a struct field, assertions to pointers, slices, maps and interfaces | not in an issue yet |
