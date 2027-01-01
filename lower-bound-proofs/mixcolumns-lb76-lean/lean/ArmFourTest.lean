import ArmChain
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 1000000
set_option maxRecDepth 6200

def singleAt (t : Bool) (L : Packet) (W : Word) (x : Mask) :=
  L.all fun A => W == A || test2 t W A x

def clearArms (t : Bool) (L : Packet) (Z : Word) :=
  L.all fun W => decide ((Z.filter (singleAt t L W)).length ≤ 2)

def shared (P : Duo) (r : Bucket) (x : Mask) :=
  hit P x || ((P.1.2.flatten.contains x || P.2.2.flatten.contains x) && r.2.flatten.contains x)

def tripleHit (P : Duo) (r : Bucket) (x : Mask) := hit P x && r.2.flatten.contains x

def spare (t : Bool) (P : Duo) (r : Bucket) (x : Mask) :=
  !(conflict t P x || (claimed t P x && responds t r.2 x))

def choicesAt (t : Bool) (i : Nat) :=
  (roster t).filter fun r => indexOf t r.2 == i

def fourTest (t : Bool) (P : Duo) :=
  let i := loc t P
  let Y := choicesAt (!t) i
  let Z := choicesAt (!t) (nextSite (!t) i)
  (choicesAt t (nextSite t i)).all fun r =>
    let B := (core t).filter (shared P r)
    (core t).any (tripleHit P r) ||
    Y.all fun y => !spare t P r y.1 ||
      Z.all fun z => !spare t P r z.1 ||
        B.any (conflict (!t) (y,z)) || !clearArms (!t) z.2 B

theorem checkFour (t : Bool) : (pool t).all (fourTest t) := by
  cases t <;> native_decide

theorem packetND (t : Bool) : ∀ r ∈ roster t, r.2.Nodup := by
  cases t <;> native_decide
#print axioms MC.Demand.checkFour
end MC.Demand
