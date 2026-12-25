// Package lib gives the address of a field that it gets as an any.
package lib

import "reflect"

func First(p any) any { return reflect.ValueOf(p).Elem().Field(0).Addr().Interface() }

func Len(s string) int { return len(s) }
