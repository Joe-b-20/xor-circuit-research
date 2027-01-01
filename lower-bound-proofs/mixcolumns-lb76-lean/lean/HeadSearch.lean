import HeadClose
namespace MC.Head
def basic : List Val := [1,2,4,8,16,32,64,128]
def vals := (List.range 256).map (BitVec.ofNat 8)

def gap (K : List Val) (t : Val) : Bool :=
  !basic.contains t && !(K.any fun x => K.contains (t ^^^ x))

def ask (K : List Val) (f : List Val → Val → Bool) :=
  match K.find? (gap K) with
  | some t => f K t
  | none =>
    let C := closure K
    let R := K.filter fun x => !C.contains x
    !R.isEmpty && R.all (f C)

def single (K : List Val) (next : List Val → Bool) (C : List Val) (t : Val) :=
  C.all fun x =>
    let y := t ^^^ x
    y == 0 || K.contains y || next (y::K)

def double (K : List Val) (next : List Val → Bool) (t : Val) :=
  vals.all fun x =>
    let y := t ^^^ x
    !(x < y) || x == 0 || K.contains x || K.contains y || next (x::y::K)

def scan : Nat → List Val → Bool
| 0,K => !complete K
| 1,K => ask K (single K (scan 0))
| n+2,K => ask K fun C t =>
    single K (scan (n+1)) C t && double K (scan n) t

def check (D : List Val) := scan 5 (fixed ++ D ++ known)
end MC.Head
