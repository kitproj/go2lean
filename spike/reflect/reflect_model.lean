import Go2Lean
open Go2Lean

/-! A model of a `reflect.Value` that can write (issue #1910).

This is a spike. go2lean does not use it, and no theorem depends on it.

The value of the caller is a tree: no two ways lead to the same memory. A `Value` is a place in the
tree (a path), or a copy. `permits` is the list of the operations that the model has, for each kind.
Each other one is outside the model, and a translator that uses it must refuse it.

`reflect_diff.lean` and `diff_test.go` compare it with the `reflect` of Go. -/

namespace spike.reflect

/-! ## Types and values -/

mutual
/-- A type of Go. `name` is "" for a type with no name. Two named types are the same exactly if
their names are, so a name has the path of its package. -/
inductive RTy where
  | bool (name : String)
  | string (name : String)
  /-- `kind` is `int`, `int8`, … -/
  | int (name kind : String) (bits : Nat)
  /-- `kind` is `uint`, `uint8`, … or `uintptr`. -/
  | uint (name kind : String) (bits : Nat)
  | ptr (name : String) (elem : RTy)
  | slice (name : String) (elem : RTy)
  | array (name : String) (len : Nat) (elem : RTy)
  | struct (name : String) (fields : List RField)
  /-- A kind with no values in the model: floats, `chan`, `func`, `map`, interfaces, … -/
  | opaque (name kind : String)
  deriving Inhabited, BEq

/-- A field of a struct. `exported` is for the name of the field: for an embedded field that is the
name of its type. -/
structure RField where
  name : String
  exported : Bool
  embedded : Bool
  tag : String
  ty : RTy
  deriving Inhabited, BEq
end

/-- A value. `nil` is the nil pointer and the nil slice. For an opaque kind the model knows only if
the value is the zero value. -/
inductive RVal where
  | bool (b : Bool)
  | string (s : GoString)
  | int (i : Int64)
  | uint (u : UInt64)
  | nil
  | ptr (v : RVal)
  | list (vs : List RVal)
  | opaque (zero : Bool)
  deriving Inhabited

def RTy.kind : RTy → String
  | .bool _ => "bool" | .string _ => "string" | .int _ k _ => k | .uint _ k _ => k
  | .ptr .. => "ptr" | .slice .. => "slice" | .array .. => "array" | .struct .. => "struct"
  | .opaque _ k => k

mutual
/-- No value of the type holds memory that another value can share. -/
def RTy.flat : RTy → Bool
  | .bool _ | .string _ | .int .. | .uint .. => true
  | .ptr .. | .slice .. | .opaque .. => false
  | .array _ _ t => t.flat
  | .struct _ fs => flatFields fs
def flatFields : List RField → Bool
  | [] => true
  | ⟨_, _, _, _, t⟩ :: fs => t.flat && flatFields fs
end

mutual
/-- The model knows the values of the type, and not only if they are zero. What is behind a pointer
or a slice does not count. -/
def RTy.known : RTy → Bool
  | .opaque .. => false
  | .array _ _ t => t.known
  | .struct _ fs => knownFields fs
  | _ => true
def knownFields : List RField → Bool
  | [] => true
  | ⟨_, _, _, _, t⟩ :: fs => t.known && knownFields fs
end

mutual
def RTy.zero : RTy → RVal
  | .bool _ => .bool false
  | .string _ => .string default
  | .int .. => .int 0
  | .uint .. => .uint 0
  | .ptr .. | .slice .. => .nil
  | .array _ n t => .list (List.replicate n t.zero)
  | .struct _ fs => .list (zeroFields fs)
  | .opaque .. => .opaque true
def zeroFields : List RField → List RVal
  | [] => []
  | ⟨_, _, _, _, t⟩ :: fs => t.zero :: zeroFields fs
end

/-! ## Places in the tree -/

inductive Step where
  /-- A field of a struct, or an element of an array or a slice. -/
  | item (i : Nat)
  | deref

def RVal.child : RVal → Step → Option RVal
  | .list vs, .item i => vs[i]?
  | .ptr v, .deref => some v
  | _, _ => none

def RVal.setChild : RVal → Step → RVal → RVal
  | .list vs, .item i, x => .list (vs.set i x)
  | .ptr _, .deref, x => .ptr x
  | v, _, _ => v

def RVal.get : RVal → List Step → Option RVal
  | v, [] => some v
  | v, s :: p => (v.child s).bind (·.get p)

def RVal.put : RVal → List Step → RVal → RVal
  | _, [], x => x
  | v, s :: p, x => match v.child s with
    | some c => v.setChild s (c.put p x)
    | none => v

/-- A `reflect.Value` that is not the zero `Value`. `sticky` and `embed` are the two read-only flags
of Go: `embed` is for an embedded field whose name is not exported, and the next `Field` drops it. -/
structure Place where
  ty : RTy
  path : List Step
  addr : Bool := false
  sticky : Bool := false
  embed : Bool := false

/-- A `reflect.Value`: `none` is the zero `Value`. -/
abbrev Value := Option Place

/-- The state is the tree of the caller. -/
abbrev M := StateT RVal GoM

def Place.ro (v : Place) : Bool := v.sticky || v.embed

def fail {α : Type} (why : String) : M α := throw (.panic ("reflect: " ++ why))

def Value.place (v : Value) : M Place :=
  match v with | some p => pure p | none => fail "the zero Value"

def Place.load (v : Place) : M RVal := do
  match (← get).get v.path with | some x => pure x | none => fail "no such place"

/-- `mustBeAssignable` of Go. -/
def Value.settable (v : Value) : M Place := do
  let p ← v.place
  if p.addr && !p.ro then pure p else fail "the Value cannot be set"

def Place.store (v : Place) (x : RVal) : M Unit := modify (·.put v.path x)

/-! ## The operations -/

/-- `reflect.ValueOf(p)`, for the tree of a pointer, and `reflect.ValueOf(x)` for another value. -/
def valueOf (t : RTy) : Value := some { ty := t, path := [] }

def Value.Kind (v : Value) : String := match v with | some p => p.ty.kind | none => "invalid"
def Value.IsValid (v : Value) : Bool := v.isSome
def Value.CanAddr (v : Value) : Bool := match v with | some p => p.addr | none => false
def Value.CanSet (v : Value) : Bool := match v with | some p => p.addr && !p.ro | none => false
def Value.CanInterface (v : Value) : M Bool := do return !(← v.place).ro

/-- `v.Interface()` for a flat type: the copy. -/
def Value.Interface (v : Value) : M RVal := do
  let p ← v.place
  if p.ro then fail "Interface of a field that is not exported" else p.load

def Value.IsNil (v : Value) : M Bool := do
  let p ← v.place
  match p.ty with
  | .ptr .. | .slice .. => match ← p.load with | .nil => pure true | _ => pure false
  | _ => fail "IsNil"

def Value.Elem (v : Value) : M Value := do
  let p ← v.place
  match p.ty with
  | .ptr _ t => match ← p.load with
    | .nil => pure none
    | _ => pure (some { ty := t, path := p.path ++ [.deref], addr := true, sticky := p.sticky, embed := p.embed })
  | _ => fail "Elem"

def Value.NumField (v : Value) : M Nat := do
  match (← v.place).ty with | .struct _ fs => pure fs.length | _ => fail "NumField"

/-- `v.Type().Field(i)`: the name, the tag, and if it is exported and embedded. -/
def Value.typeField (v : Value) (i : Int) : M RField := do
  match (← v.place).ty with
  | .struct _ fs =>
    if i < 0 then fail "Field index" else
    match fs[i.toNat]? with | some f => pure f | none => fail "Field index"
  | _ => fail "Field"

def Value.Field (v : Value) (i : Int) : M Value := do
  let f ← v.typeField i
  let p ← v.place
  let hidden := !f.exported
  return some { ty := f.ty, path := p.path ++ [.item i.toNat], addr := p.addr, sticky := (p.sticky || (hidden && !f.embedded)), embed := (hidden && f.embedded) }

def Value.Len (v : Value) : M Nat := do
  let p ← v.place
  match p.ty, ← p.load with
  | .string _, .string s => pure s.data.size
  | .array _ n _, _ => pure n
  | .slice .., .list vs => pure vs.length
  | .slice .., _ => pure 0
  | _, _ => fail "Len"

/-- An element of a slice can be set also if the slice cannot. Both read-only flags become the one
that stays. -/
def Value.Index (v : Value) (i : Int) : M Value := do
  let p ← v.place
  let n ← match p.ty with | .array .. | .slice .. => v.Len | _ => fail "Index"
  if i < 0 || n ≤ i.toNat then fail "index out of range" else
  match p.ty with
  | .array _ _ t => return some { ty := t, path := p.path ++ [.item i.toNat], addr := p.addr, sticky := p.ro }
  | .slice _ t => return some { ty := t, path := p.path ++ [.item i.toNat], addr := true, sticky := p.ro }
  | _ => fail "Index"

def Value.getBool (v : Value) : M Bool := do
  match ← (← v.place).load with | .bool b => pure b | _ => fail "Bool"
def Value.getInt (v : Value) : M Int64 := do
  match ← (← v.place).load with | .int i => pure i | _ => fail "Int"
def Value.getUint (v : Value) : M UInt64 := do
  match ← (← v.place).load with | .uint u => pure u | _ => fail "Uint"
/-- `v.String()`, which for another kind is the name of the type. -/
def Value.getString (v : Value) : M GoString := do
  match ← (← v.place).load with | .string s => pure s | _ => fail "String"

def truncInt (bits : Nat) (i : Int64) : Int64 := Int64.ofInt (i.toInt.bmod (2 ^ bits))
def truncUint (bits : Nat) (u : UInt64) : UInt64 := UInt64.ofNat (u.toNat % 2 ^ bits)

def Value.OverflowInt (v : Value) (i : Int64) : M Bool := do
  match (← v.place).ty with | .int _ _ bits => pure (truncInt bits i != i) | _ => fail "OverflowInt"
def Value.OverflowUint (v : Value) (u : UInt64) : M Bool := do
  match (← v.place).ty with | .uint _ _ bits => pure (truncUint bits u != u) | _ => fail "OverflowUint"

mutual
/-- A field with the name `_` does not count. That is so for a struct that `==` accepts too. -/
def isZero : RTy → RVal → Bool
  | .array _ _ t, .list vs => vs.all (isZero t)
  | .struct _ fs, .list vs => zeroAll fs vs
  | _, .bool b => !b
  | _, .string s => s.data.isEmpty
  | _, .int i => i == 0
  | _, .uint u => u == 0
  | _, .nil => true
  | _, .opaque z => z
  | _, _ => false
def zeroAll : List RField → List RVal → Bool
  | ⟨n, _, _, _, t⟩ :: fs, v :: vs => (isZero t v || n == "_") && zeroAll fs vs
  | _, _ => true
end

def Value.IsZero (v : Value) : M Bool := do
  let p ← v.place
  return isZero p.ty (← p.load)

def Value.SetBool (v : Value) (b : Bool) : M Unit := do
  let p ← v.settable
  match p.ty with | .bool _ => p.store (.bool b) | _ => fail "SetBool"
def Value.SetString (v : Value) (s : GoString) : M Unit := do
  let p ← v.settable
  match p.ty with | .string _ => p.store (.string s) | _ => fail "SetString"
/-- The bits that do not fit are dropped. -/
def Value.SetInt (v : Value) (i : Int64) : M Unit := do
  let p ← v.settable
  match p.ty with | .int _ _ bits => p.store (.int (truncInt bits i)) | _ => fail "SetInt"
def Value.SetUint (v : Value) (u : UInt64) : M Unit := do
  let p ← v.settable
  match p.ty with | .uint _ _ bits => p.store (.uint (truncUint bits u)) | _ => fail "SetUint"

/-- `v.SetZero()`, and `v.Set(reflect.Zero(v.Type()))`. -/
def Value.SetZero (v : Value) : M Unit := do
  let p ← v.settable
  p.store p.ty.zero

/-- `v.Set(reflect.New(v.Type().Elem()))`. The memory is new, so the value is a tree after it. -/
def Value.SetNew (v : Value) : M Unit := do
  let p ← v.settable
  match p.ty with | .ptr _ t => p.store (.ptr t.zero) | _ => fail "Set"

/-- `v.Set(reflect.MakeSlice(v.Type(), n, n))`. -/
def Value.SetMakeSlice (v : Value) (n : Int) : M Unit := do
  let p ← v.settable
  match p.ty with
  | .slice _ t => if n < 0 then fail "MakeSlice" else p.store (.list (List.replicate n.toNat t.zero))
  | _ => fail "MakeSlice"

/-- `v.Set(reflect.ValueOf([]byte(s)))`: the slice is a new one. -/
def Value.SetBytesOf (v : Value) (s : GoString) : M Unit := do
  let p ← v.settable
  match p.ty with
  | .slice _ (.uint "" "uint8" _) => p.store (.list (s.data.toList.map fun b => .uint b.toUInt64))
  | _ => fail "Set"

/-- `v.Set(x)` for two places of one flat type: a copy. -/
def Value.Set (v x : Value) : M Unit := do
  let p ← v.settable
  let q ← x.place
  if q.ro then fail "Set from a field that is not exported" else
  if p.ty == q.ty then p.store (← q.load) else fail "Set"

/-! ## The list -/

inductive Op where
  | Kind | IsValid | CanAddr | CanSet | CanInterface | Interface | IsNil | Elem | NumField
  | typeField (i : Int) | Field (i : Int) | Len | Index (i : Int)
  | Bool | Int | Uint | String | OverflowInt (i : Int64) | OverflowUint (u : UInt64) | IsZero
  | SetBool (b : Bool) | SetString (s : GoString) | SetInt (i : Int64) | SetUint (u : UInt64)
  | SetZero | SetNew | SetMakeSlice (n : Int) | SetBytesOf (s : GoString) | Set

/-- Is the operation in the model, for a value of the type `t` (`none`: the zero `Value`)? `from` is
the type of the argument of `Set`. An operation that is not is an error of the translator, and not a
panic. -/
def permits (op : Op) (t source : Option RTy) : Bool :=
  let unknown := match t with | some (.opaque ..) => true | _ => false
  let isString := match t with | some (.string _) => true | _ => false
  match op with
  | .Kind | .IsValid | .CanAddr | .CanSet | .CanInterface => true
  | .NumField | .typeField _ | .Field _ => true
  | .Bool | .Int | .Uint | .OverflowInt _ | .OverflowUint _ => true
  | .SetBool _ | .SetString _ | .SetInt _ | .SetUint _ => true
  | .SetBytesOf _ => !unknown                    -- an `any` can hold it
  | .IsNil | .Elem | .Len => !unknown            -- a map, an interface, …
  | .Index _ => !unknown && !isString            -- a byte of a string has no place in the tree
  | .String => isString                          -- else the name of the type
  | .Interface => t.all (·.flat)                 -- else the result shares memory
  | .IsZero => t.all (·.known)
  | .SetZero => true
  | .SetNew => match t with                      -- a zero value behind the pointer
    | some (.ptr _ e) => e.known
    | _ => !unknown
  | .SetMakeSlice _ => match t with
    | some (.slice _ e) => e.known
    | _ => true
  | .Set => match t, source with                 -- else `assignTo` decides, or the two share memory
    | some t, some s => t == s && t.flat
    | _, _ => true

end spike.reflect
