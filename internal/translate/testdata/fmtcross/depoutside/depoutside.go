// Package depoutside has functions that call a method of their argument (issue #1161).
package depoutside

// Text calls it.
func Text(e error) string { return e.Error() }

// Same gives it back.
func Same(e error) error { return e }

// Len calls nothing of it.
func Len(es []error) int { return len(es) }
