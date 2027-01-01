import Atlas
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

abbrev Needs := List (Mask × Word)

def needs (D : Diagram) : Needs :=
  D.2.2.flatMap fun p =>
    let b := p.1 ^^^ D.2.1
    (b,[p.1]) :: p.2.flatMap fun w =>
      if w.length = 4 then
        let v := w.erase b
        v.map fun x => (x,p.1::v.erase x)
      else []

def separate (A B : Word) := A.all fun x => !B.contains x
def overTwo (L : Bundle) :=
  L.any fun a => L.any fun b => separate a b &&
    L.any fun c => separate a c && separate b c
def here (L : Needs) (x : Mask) := ((L.filter fun p => p.1 == x).map Prod.snd)
def excess (L : Needs) :=
  let hot := (L.map Prod.fst).filter fun x => overTwo (here L x)
  hot.any fun x => hot.any fun y => x != y

def clash (t : Bool) (A B : Diagram) :=
  A.2.2.any fun p =>
    let S := differences p.2
    B.2.2.any fun q => p.1 != q.1 && q.2.any fun a => q.2.any fun b =>
      a != b && (S.contains (reduceWord (a ++ b)) ||
        S.contains (reduceWord (a ++ b ++ marker t A.1)))

def testPair (t : Bool) (A B : Diagram) :=
  A.1 != prevSite t B.1 || excess (needs A ++ needs B) || clash t A B

def noNext (t : Bool) :=
  let G := atlas t
  G.all fun A => G.all fun B => testPair t A B
end MC.Lane
