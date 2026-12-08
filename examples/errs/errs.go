// Package errs uses the error values that go2lean has models of
// (lean/Go2Lean/Errors.lean): sentinels, %w in fmt.Errorf, errors.Is,
// errors.As, errors.Join and errors.Unwrap, and an error type of the package.
// The differential test runs these functions in Go and in Lean, so it
// compares the models with Go.
package errs

import (
	"errors"
	"fmt"
	"strconv"
)

// ErrNotFound is the error of a key that is not in the table.
var ErrNotFound = errors.New("not found")

// ErrEmpty is the error of an empty key.
var ErrEmpty = errors.New("empty key")

// KeyError is an error about a key, with a code. It wraps Err.
type KeyError struct {
	Key  string
	Code int
	Err  error
}

// Error gives the text of the error.
//
//lean:ensures true
func (e KeyError) Error() string {
	return fmt.Sprintf("key %q: %v", e.Key, e.Err)
}

// Unwrap gives the error that e wraps.
//
//lean:ensures true
func (e KeyError) Unwrap() error {
	return e.Err
}

// Find gives the value of key in a table with one key, "a".
//
//lean:ensures (err == nil) == (key == "a")
//lean:ensures err == nil ==> n == 1
//lean:ensures (key == "") == errors.Is(err, ErrEmpty)
//lean:ensures (key != "" && key != "a") == errors.Is(err, ErrNotFound)
//lean:ensures (key == "") == (err == ErrEmpty)
func Find(key string) (n int, err error) {
	if key == "" {
		return 0, ErrEmpty
	}
	if key != "a" {
		return 0, fmt.Errorf("find %q: %w", key, ErrNotFound)
	}
	return 1, nil
}

// Lookup is Find, with the error in a KeyError.
//
//lean:ensures (result1 == nil) == (key == "a")
//lean:ensures (key != "" && key != "a") == errors.Is(result1, ErrNotFound)
//lean:ensures (key == "") == errors.Is(result1, ErrEmpty)
func Lookup(key string, code int) (int, error) {
	n, err := Find(key)
	if err != nil {
		return 0, KeyError{Key: key, Code: code, Err: err}
	}
	return n, nil
}

// IsNotFound tells if err is ErrNotFound or wraps it.
//
//lean:ensures result == errors.Is(err, ErrNotFound)
func IsNotFound(err error) bool {
	return errors.Is(err, ErrNotFound)
}

// IsNil is errors.Is with a nil target.
//
//lean:ensures result == (err == nil)
func IsNil(err error) bool {
	return errors.Is(err, nil)
}

// CodeOf gives the code of the first KeyError in the chain of err, or -1 if
// there is none.
//
//lean:ensures err == nil ==> result == -1
func CodeOf(err error) int {
	var ke KeyError
	if errors.As(err, &ke) {
		return ke.Code
	}
	return -1
}

// LookupCode gives the code of the KeyError in the error of Lookup2.
//
//lean:ensures key == "a" ==> result == -1
//lean:ensures key != "a" ==> result == code
func LookupCode(key string, code int) int {
	var err error
	if key != "a" {
		err = fmt.Errorf("lookup: %w", KeyError{Key: key, Code: code, Err: ErrNotFound})
	}
	var ke KeyError
	if !errors.As(err, &ke) {
		return -1
	}
	return ke.Code
}

// HasKeyError is errors.As in an assignment.
//
//lean:ensures result == (key != "a")
func HasKeyError(key string, code int) bool {
	var err error
	if key != "a" {
		err = KeyError{Key: key, Code: code}
	}
	var ke KeyError
	ok := errors.As(err, &ke)
	return ok
}

// AsInReturn is errors.As in a return.
//
//lean:ensures result == (code != 0)
func AsInReturn(code int) bool {
	var err error
	if code != 0 {
		err = fmt.Errorf("code %d: %w", code, KeyError{Code: code})
	}
	var ke KeyError
	return errors.As(err, &ke)
}

// Both wraps two errors with two %w verbs: a nil error is not wrapped.
//
//lean:ensures result != nil
//lean:ensures errors.Is(result, ErrNotFound) == a
//lean:ensures errors.Is(result, ErrEmpty) == b
func Both(a, b bool) error {
	var e1, e2 error
	if a {
		e1 = ErrNotFound
	}
	if b {
		e2 = ErrEmpty
	}
	return fmt.Errorf("both: %w and %w", e1, e2)
}

// Joined is errors.Join of two errors that can be nil.
//
//lean:ensures (result == nil) == (!a && !b)
//lean:ensures errors.Is(result, ErrNotFound) == a
//lean:ensures errors.Is(result, ErrEmpty) == b
func Joined(a, b bool) error {
	var e1, e2 error
	if a {
		e1 = fmt.Errorf("a: %w", ErrNotFound)
	}
	if b {
		e2 = ErrEmpty
	}
	return errors.Join(e1, e2)
}

// UnwrapOnce is errors.Unwrap of an error with one %w.
//
//lean:ensures result
func UnwrapOnce(key string) bool {
	err := fmt.Errorf("key %q: %w", key, ErrNotFound)
	return errors.Unwrap(err) == ErrNotFound
}

// UnwrapJoin is errors.Unwrap of errors.Join: nil, because a joined error
// has an Unwrap() []error method.
//
//lean:ensures result
func UnwrapJoin() bool {
	return errors.Unwrap(errors.Join(ErrNotFound, ErrEmpty)) == nil
}

// NewIsNotSentinel shows that errors.New makes a new error: an error with
// the same text is not ErrNotFound.
//
//lean:ensures !result
func NewIsNotSentinel() bool {
	return errors.Is(errors.New("not found"), ErrNotFound)
}

// PlainErrorf is fmt.Errorf with %v: it does not wrap the error.
//
//lean:ensures !result
func PlainErrorf() bool {
	return errors.Is(fmt.Errorf("x: %v", ErrNotFound), ErrNotFound)
}

// IsSyntax tells if strconv.Atoi gives a syntax error for s.
//
//lean:ensures true
func IsSyntax(s string) bool {
	_, err := strconv.Atoi(s)
	return errors.Is(err, strconv.ErrSyntax)
}

// IsRange tells if strconv.ParseUint gives a range error for s.
//
//lean:ensures true
func IsRange(s string) bool {
	_, err := strconv.ParseUint(s, 10, 8)
	return errors.Is(err, strconv.ErrRange)
}

// Text gives the text of an error, or "" for nil.
//
//lean:ensures err == nil ==> result == ""
func Text(err error) string {
	if err == nil {
		return ""
	}
	return err.Error()
}

// KeyText gives the text of a KeyError.
//
//lean:ensures true
func KeyText(key string, code int) string {
	return Text(KeyError{Key: key, Code: code, Err: ErrEmpty})
}

// CodeError is an error type with no Unwrap method. Its text is Msg, so the
// differential test compares the text with Go.
type CodeError struct {
	Code int
	Msg  string
}

// Error gives the message.
//
//lean:ensures result == e.Msg
func (e CodeError) Error() string {
	return e.Msg
}

// FirstCode is errors.As on errors.Join: the first CodeError, depth first.
//
//lean:ensures result == 3
func FirstCode(a, b string) int {
	err := errors.Join(fmt.Errorf("x: %w", CodeError{Code: 3, Msg: a}), CodeError{Code: 4, Msg: b})
	var ce CodeError
	if errors.As(err, &ce) {
		return ce.Code
	}
	return -1
}

// SecondCode is errors.As on two %w verbs, where the first is not a
// CodeError.
//
//lean:ensures result == 5
func SecondCode(a string) int {
	err := fmt.Errorf("%w, %w", ErrEmpty, CodeError{Code: 5, Msg: a})
	var ce CodeError
	if errors.As(err, &ce) {
		return ce.Code
	}
	return -1
}

// JoinText is errors.Join of two CodeErrors and nil: its text is the two
// texts with a new line between them.
//
//lean:ensures result != nil
func JoinText(a, b string) error {
	return errors.Join(CodeError{Code: 1, Msg: a}, nil, CodeError{Code: 2, Msg: b})
}

// NestedCode is errors.As through the Unwrap method of a KeyError.
//
//lean:ensures result == code
func NestedCode(code int) int {
	var err error = KeyError{Key: "k", Err: CodeError{Code: code, Msg: "m"}}
	var ce CodeError
	if errors.As(err, &ce) {
		return ce.Code
	}
	return -1
}

// MakeCodeError gives a CodeError, which fmt prints with its Error method.
//
//lean:ensures result.Code == code
func MakeCodeError(code int, msg string) CodeError {
	return CodeError{Code: code, Msg: msg}
}
