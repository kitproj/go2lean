// Package reflectmeta is the differential probe of the read-only reflect
// metadata that the translator dispatches (issue #620): ValueOf, TypeOf,
// Value.IsValid, Value.Kind, Value.Type, Type.Kind, Type.Name, Type.String,
// Kind.String and the equality of Types. Each function observes an argument
// of a statically known type, a parameter that run-diff fills (so nil and
// non-nil pointers, nil and empty slices and maps), or an explicit typed nil,
// a conversion or a constant. The result is a text that run-diff compares
// between Go and the model, including a panic.
package reflectmeta

import (
	"reflect"
	"strconv"
)

func kindText(k uint) string {
	return strconv.Itoa(int(k)) + ":" + reflect.Kind(k).String()
}

// The text of every Kind number, also of the numbers that are not kinds.
func KindString(k uint) string {
	return reflect.Kind(k).String()
}

func KindStringSmall(k uint8) string {
	return reflect.Kind(k).String() + " " + kindText(uint(k%30))
}

// valueText observes a Value: valid, its Kind, and its Type if it has one.
func valueText(v reflect.Value) string {
	s := "valid=" + strconv.FormatBool(v.IsValid()) + " kind=" + kindText(uint(v.Kind())) + "/" + v.Kind().String()
	if v.IsValid() {
		t := v.Type()
		s += " type=" + t.String() + " name=" + t.Name() + " tkind=" + kindText(uint(t.Kind())) + "/" + t.Kind().String()
	}
	return s
}

// typeText observes a Type that is not nil.
func typeText(t reflect.Type) string {
	return "type=" + t.String() + " name=" + t.Name() + " kind=" + kindText(uint(t.Kind())) + "/" + t.Kind().String()
}

func OfBool(x bool) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfInt(x int) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfInt8(x int8) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfInt16(x int16) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfInt32(x int32) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfInt64(x int64) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfUint(x uint) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfUint8(x uint8) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfUint16(x uint16) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfUint32(x uint32) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfUint64(x uint64) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfUintptr(x uintptr) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfFloat32(x float32) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfFloat64(x float64) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfString(x string) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfByte(x byte) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfRune(x rune) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfPtrInt(n int) string {
	var x *int
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfPtrPtrString(n int) string {
	var x **string
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfSliceByte(x []byte) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfSliceRune(x []rune) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfSliceSlice(x [][]float64) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfArray0(x [0]string) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfArray3(x [3]int) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfArrayArray(x [2][5]uint8) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfMapStringInt(x map[string]int) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfPtrArray(n int) string {
	var x *[3][]uint64
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfPtrSlice(n int) string {
	var x *[]int
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

func OfSliceMap(x []map[int8]string) string {
	return valueText(reflect.ValueOf(x)) + " | " + typeText(reflect.TypeOf(x))
}

// Untyped nil: the invalid Value and the nil Type.
func NilValue(n int) string {
	v := reflect.ValueOf(nil)
	return valueText(v) + " type-nil=" + strconv.FormatBool(reflect.TypeOf(nil) == nil)
}

// Value.Type of the invalid Value panics.
func NilValueType(n int) string {
	return reflect.ValueOf(nil).Type().String()
}

// The nil Type has no methods.
func NilTypeKind(n int) uint {
	return uint(reflect.TypeOf(nil).Kind())
}

func NilTypeString(n int) string {
	return reflect.TypeOf(nil).String()
}

func NilTypeName(n int) string {
	return reflect.TypeOf(nil).Name()
}

// The zero Value is the invalid Value; the zero Type is nil.
func ZeroValue(n int) string {
	var v reflect.Value
	return valueText(v)
}

func ZeroValueType(n int) string {
	var v reflect.Value
	return v.Type().String()
}

func ZeroType(n int) bool {
	var t reflect.Type
	return t == nil
}

func ZeroTypeKind(n int) uint {
	var t reflect.Type
	return uint(t.Kind())
}

// Typed nils have a type, a kind and a valid Value.
func TypedNils(n int) string {
	return valueText(reflect.ValueOf((*int)(nil))) + " | " +
		valueText(reflect.ValueOf([]byte(nil))) + " | " +
		valueText(reflect.ValueOf(map[string]int(nil))) + " | " +
		typeText(reflect.TypeOf((*[3]string)(nil))) + " | " +
		typeText(reflect.TypeOf([]string(nil))) + " | " +
		typeText(reflect.TypeOf(map[int8][]bool(nil))) + " | " +
		typeText(reflect.TypeOf((map[[2]byte][]*rune)(nil))) + " | " +
		typeText(reflect.TypeOf(map[float64]bool(nil)))
}

// Constants take their default type; conversions and named constants their own.
const big = 1 << 40

func Constants(n int) string {
	return typeText(reflect.TypeOf(1)) + " | " +
		typeText(reflect.TypeOf('x')) + " | " +
		typeText(reflect.TypeOf(1.5)) + " | " +
		typeText(reflect.TypeOf(2i)) + " | " +
		typeText(reflect.TypeOf("s")) + " | " +
		typeText(reflect.TypeOf(true)) + " | " +
		typeText(reflect.TypeOf(big)) + " | " +
		typeText(reflect.TypeOf(int8(3))) + " | " +
		typeText(reflect.TypeOf(uint8(255))) + " | " +
		typeText(reflect.TypeOf(float32(1))) + " | " +
		typeText(reflect.TypeOf(complex64(1))) + " | " +
		typeText(reflect.TypeOf(uintptr(7))) + " | " +
		typeText(reflect.TypeOf([]int{})) + " | " +
		typeText(reflect.TypeOf([2]bool{})) + " | " +
		typeText(reflect.TypeOf(map[string]string{}))
}

// A conversion of a variable keeps the converted type.
func Conversions(x int, f float64, s string) string {
	return typeText(reflect.TypeOf(int64(x))) + " | " +
		typeText(reflect.TypeOf(uint8(x))) + " | " +
		typeText(reflect.TypeOf(float32(f))) + " | " +
		typeText(reflect.TypeOf([]byte(s))) + " | " +
		typeText(reflect.TypeOf([]rune(s))) + " | " +
		typeText(reflect.TypeOf(string(rune(x)))) + " | " +
		valueText(reflect.ValueOf(int32(x)))
}

// Equality of Types: identity of the types, not of the names or the values.
func tf(ok bool) string {
	if ok {
		return "T"
	}
	return "F"
}

func TypeEquality(a int, b int64, bs []byte, us []uint8, rs []rune, is []int32) string {
	s := ""
	var p, q *int
	s += tf(reflect.TypeOf(a) == reflect.TypeOf(a))
	s += tf(reflect.TypeOf(a) == reflect.TypeOf(b))
	s += tf(reflect.TypeOf(a) != reflect.TypeOf(b))
	s += tf(reflect.TypeOf(p) == reflect.TypeOf(q))
	s += tf(reflect.TypeOf(p) == reflect.TypeOf(a))
	s += tf(reflect.TypeOf(bs) == reflect.TypeOf(us))
	s += tf(reflect.TypeOf(rs) == reflect.TypeOf(is))
	s += tf(reflect.TypeOf(bs) == reflect.TypeOf(rs))
	s += tf(reflect.TypeOf([3]int{}) == reflect.TypeOf([3]int{}))
	s += tf(reflect.TypeOf([3]int{}) == reflect.TypeOf([4]int{}))
	s += tf(reflect.TypeOf(map[string]int{}) == reflect.TypeOf(map[string]int(nil)))
	s += tf(reflect.TypeOf(map[string]int{}) == reflect.TypeOf(map[string]int64{}))
	s += tf(reflect.TypeOf(float64(0)) == reflect.TypeOf(1.5))
	s += tf(reflect.TypeOf(uintptr(0)) == reflect.TypeOf(uint(0)))
	s += tf(reflect.TypeOf(a) == nil)
	s += tf(reflect.TypeOf(nil) == nil)
	s += tf(nil == reflect.TypeOf(nil))
	s += tf(reflect.TypeOf((*int)(nil)) == nil)
	s += tf(reflect.TypeOf(nil) != nil)
	t1 := reflect.TypeOf(bs)
	t2 := reflect.ValueOf(us).Type()
	s += tf(t1 == t2)
	s += tf(reflect.ValueOf(a).Type() == reflect.TypeOf(a))
	return s
}

// Kind constants, switches and Kind.String of arbitrary kinds, as numbers.
func KindSwitch(x int, k uint) string {
	var p *int
	s := ""
	switch reflect.ValueOf(x).Kind() {
	case reflect.Int, reflect.Int64:
		s += "int"
	case reflect.String:
		s += "string"
	default:
		s += "other"
	}
	if reflect.TypeOf(p).Kind() == reflect.Ptr && reflect.TypeOf(p).Kind() == reflect.Pointer {
		s += " ptr"
	}
	if reflect.ValueOf([]int(nil)).Kind() != reflect.Slice {
		s += " bad"
	}
	if reflect.ValueOf(nil).Kind() == reflect.Invalid {
		s += " invalid"
	}
	return s + " " + reflect.Kind(k%40).String() + " " + reflect.Kind(k).String()
}

// Values and Types as parameters, results and variables.
func pass(v reflect.Value) reflect.Value { return v }

func passType(t reflect.Type) reflect.Type { return t }

func NewPointer(x int, s string) string {
	p := new(int)
	*p = x
	q := new(string)
	*q = s
	return valueText(reflect.ValueOf(p)) + " | " + typeText(reflect.TypeOf(q))
}

func Passing(x int, s string) string {
	v := pass(reflect.ValueOf(x))
	w := reflect.ValueOf(s)
	var u reflect.Value
	if x > 0 {
		u = w
	}
	t := passType(v.Type())
	var tt reflect.Type = reflect.TypeOf(s)
	if x < 0 {
		tt = t
	}
	return valueText(v) + " | " + valueText(w) + " | " + valueText(u) + " | " + typeText(t) + " | " + typeText(tt)
}
