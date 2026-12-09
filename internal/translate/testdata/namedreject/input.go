package namedreject

type List[T any] []T

type Fn func(int) int

type P *int

type Ch chan int

type Handlers map[string]func()

func (l List[T]) Len() int { return len(l) }

type Shape interface{ Area() int }

type Sq struct{ S int }

func (s Sq) Area() int { return s.S }

// An interface of the package in a struct or in a named type.
type Holder struct{ S Shape }

type Shapes []Shape

type Cm int

func (c Cm) Area() int { return int(c) }

// A named type that is not a struct as an interface of the package.
func AsShape(c Cm) Shape { return c }
