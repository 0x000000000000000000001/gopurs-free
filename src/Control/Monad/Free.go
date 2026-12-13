package free

import "gopurs/output/gopurs_runtime"

// Uses gopurs_runtime.Value and Apply for higher-kinded existential bind
// continuations (Free f a sequences intermediate types b across BindLeaf.K).
// Free values cross the FFI boundary as opaque *FreeObj handles.

type bindTree interface {
	isBindTree()
}

type FreeObj struct {
	Tag       int // 0 = Pure, 1 = Lift
	ValueOrFa gopurs_runtime.Value
	Binds     bindTree
}

type BindLeaf struct {
	K gopurs_runtime.Value
}

func (*BindLeaf) isBindTree() {}

type BindNode struct {
	Left  bindTree
	Right bindTree
}

func (*BindNode) isBindTree() {}

func PureImpl(a gopurs_runtime.Value) *FreeObj {
	return &FreeObj{Tag: 0, ValueOrFa: a}
}

func LiftF(fa gopurs_runtime.Value) *FreeObj {
	return &FreeObj{Tag: 1, ValueOrFa: fa}
}

func BindImpl(free *FreeObj, k gopurs_runtime.Value) *FreeObj {
	var newBinds bindTree
	if free.Binds == nil {
		newBinds = &BindLeaf{K: k}
	} else {
		newBinds = &BindNode{Left: free.Binds, Right: &BindLeaf{K: k}}
	}
	return &FreeObj{Tag: free.Tag, ValueOrFa: free.ValueOrFa, Binds: newBinds}
}

func unboxFree(v gopurs_runtime.Value) *FreeObj {
	if f, ok := v.AnyVal().(*FreeObj); ok {
		return f
	}
	return gopurs_runtime.Unbox[*FreeObj](v)
}

func ResumePrime(k, j gopurs_runtime.Value, f *FreeObj) gopurs_runtime.Value {
	for {
		if f.Tag == 0 { // Pure
			curr := f.Binds
			var stack []bindTree
			var first gopurs_runtime.Value
			hasFirst := false

			for curr != nil {
				switch node := curr.(type) {
				case *BindLeaf:
					first = node.K
					hasFirst = true
					curr = nil
				case *BindNode:
					stack = append(stack, node.Right)
					curr = node.Left
				default:
					curr = nil
				}
			}

			if !hasFirst {
				return gopurs_runtime.Apply(j, f.ValueOrFa)
			}

			var restBinds bindTree
			for _, s := range stack {
				if restBinds == nil {
					restBinds = s
				} else {
					restBinds = &BindNode{Left: s, Right: restBinds}
				}
			}

			f2 := unboxFree(gopurs_runtime.Apply(first, f.ValueOrFa))

			var newBinds bindTree
			if f2.Binds == nil {
				newBinds = restBinds
			} else if restBinds == nil {
				newBinds = f2.Binds
			} else {
				newBinds = &BindNode{Left: f2.Binds, Right: restBinds}
			}

			f = &FreeObj{Tag: f2.Tag, ValueOrFa: f2.ValueOrFa, Binds: newBinds}
		} else { // Lift
			binds := f.Binds
			cont := gopurs_runtime.Func(func(b gopurs_runtime.Value) gopurs_runtime.Value {
				return gopurs_runtime.Any(&FreeObj{Tag: 0, ValueOrFa: b, Binds: binds})
			})
			return gopurs_runtime.Apply(gopurs_runtime.Apply(k, f.ValueOrFa), cont)
		}
	}
}
