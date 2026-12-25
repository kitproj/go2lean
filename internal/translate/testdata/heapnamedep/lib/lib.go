// Package lib gives the address of a field that it gets as an any or through an interface.
package lib

import (
	"encoding/json"
	"reflect"
)

func First(p any) any { return reflect.ValueOf(p).Elem().Field(0).Addr().Interface() }

func Len(s string) int { return len(s) }

type I interface{ Get() *int }

func Call(i I) *int { return i.Get() }

type J struct{ X I }

func (j J) Get() *int { return j.X.Get() }

type Box[T any] struct{ v T }

func (b *Box[T]) Put(v T) { b.v = v }

func (b *Box[T]) Take() T { return b.v }

func Save(v any) error { _, err := json.Marshal(v); return err }
