# A `reflect.Value` that can write

Step 1 of the plan in [#1910](https://github.com/kitproj/go2lean/issues/1910).
This is a spike: go2lean does not use it, and no theorem depends on it.

- [reflect_model.lean](reflect_model.lean) has the model, and the list of the operations (`permits`).
- [diff_test.go](diff_test.go) and [reflect_diff.lean](reflect_diff.lean) run each operation in Go and in the model, and compare the two.

## What the model assumes

**The value of the caller is a tree: no two ways lead to the same memory.**
A `Value` is a path in that tree. With a pointer in two fields, a write through one of them changes both in Go, and only one in the model.
A theorem that uses this model must say so.

## The list

An operation that is not in this list is outside the model. A translator that uses the model must refuse it.
"Panics" means that Go panics for that kind, and the model does too.

| Operation | In the model for |
|---|---|
| `Kind`, `IsValid`, `CanAddr`, `CanSet`, `CanInterface` | each kind |
| `NumField`, `Field(i)`, `Type().Field(i)` (the name, the tag, exported, embedded) | structs. Each other kind panics |
| `Elem` | pointers. Not interfaces |
| `Index(i)` | slices and arrays. Not strings |
| `Len` | strings, slices and arrays. Not maps and channels |
| `IsNil` | pointers and slices. Not maps, interfaces, channels and functions |
| `Bool`, `Int`, `Uint` | their kinds. Each other kind panics |
| `String` | strings. For each other kind it gives the name of the type, which the model does not have |
| `Interface` | a flat type: no pointer, slice, map, function, channel or interface in it, and no float. The result is a copy |
| `IsZero` | each type with no float, map, interface, channel or function in it |
| `OverflowInt`, `OverflowUint` | their kinds. Each other kind panics |
| `SetBool`, `SetString`, `SetInt`, `SetUint` | their kinds. Each other kind panics |
| `SetZero()`, `Set(reflect.Zero(v.Type()))` | each kind |
| `Set(reflect.New(v.Type().Elem()))` | pointers to a type of which the model has the values |
| `Set(reflect.MakeSlice(v.Type(), n, n))` | slices of such a type |
| `Set(reflect.ValueOf([]byte(s)))` | `[]byte`, and a named type of it |
| `Set(x)`, for an `x` that is a place of the same tree | two values of one flat type |

Some that are not in it: `Addr`, `Convert`, `Call`, `Method`, `Bytes`, `Slice`, `SetLen`, `SetMapIndex`, `reflect.Append`, `reflect.Copy`, `Pointer`.
`envconfig` needs `Addr().Interface()` for its own call of itself, and to look for the methods of a type. That is not solved here.

## The two read-only flags

Go has two flags for a value that it got through a field that is not exported. The difference decides what can be written:

- A hidden field that is not embedded makes all below it read-only.
- A hidden field that **is** embedded is read-only, but its exported fields can be set. `Field` drops this flag, and `Elem` keeps it.
- `Index` turns the second flag into the first. So the elements of a slice that is read-only in either way stay read-only, with all below them.

## What the test covers

Each operation, with some arguments each, on each place of a value of 43 types: each kind, named types, and some structs and arrays.
Each type is below an exported, a hidden and two embedded fields, and one more level of these, and also behind pointers, in slices and in an array.
Each is tested for a pointer to the value and for a copy of it.
For a write, the test compares the whole tree after it.

What it does not cover:

- **The text of a panic.** It compares only that both panic.
- More than one write. Each operation starts from the same value.
- A type that reaches itself. A type of the model is finite, so there is none.
- 32-bit platforms: `int`, `uint` and `uintptr` have 64 bits.
