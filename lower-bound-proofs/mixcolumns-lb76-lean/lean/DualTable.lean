import DualSupport
namespace MC.Dual
open MC.Short MC.Sharing MC.Reverse MC.Lane
set_option maxHeartbeats 4000000
set_option maxRecDepth 7000

abbrev Duo := Bucket × Bucket
def duo (t : Bool) (h k : Mask) : Duo := ((h,bucket t h),(k,bucket t k))
def loc (t : Bool) (P : Duo) :=
  (cachedRows t).findIdx (fun y => P.1.2.any (·.contains y)) % 8
def pool (t : Bool) : List Duo :=
  let L := fullRows (core t)
  let B := pairs (core t)
  L.flatMap fun a =>
    (L.filter fun b => decide (a.1 < b.1) && place t a.2 == place t b.2 &&
      !B.contains (a.1 ^^^ b.1)).map fun b => (a,b)

def conflict (t : Bool) (P : Duo) (z : Mask) :=
  responds t P.1.2 z && responds t P.2.2 z

def compatible (P Q : Duo) :=
  !(conflict false P Q.1.1 || conflict false P Q.2.1 ||
    conflict true Q P.1.1 || conflict true Q P.2.1 ||
    Matching.boundaryPairs.any fun p => conflict false P p.2 && conflict true Q p.1)

def linked (i j : Nat) := i == j || i == (j + 1) % 8
def edge (P Q : Duo) := linked (loc false P) (loc true Q) && compatible P Q
def forwardList := pool false
def transposeList := pool true
def graph := forwardList.flatMap fun P =>
  (transposeList.filter (edge P)).map fun Q => (P,Q)
def front (P : Duo) := (graph.filter fun v => v.1 == P).map Prod.snd
def back (Q : Duo) := (graph.filter fun v => v.2 == Q).map Prod.fst
def sameF (P : Duo) := (front P).filter fun Q => loc false P == loc true Q
def sameT (Q : Duo) := (back Q).filter fun P => loc false P == loc true Q

def bothWays (a b : Bucket) := responds false a.2 b.1 && responds true b.2 a.1
def matched (P Q : Duo) :=
  (bothWays P.1 Q.1 && bothWays P.2 Q.2) || (bothWays P.1 Q.2 && bothWays P.2 Q.1)

def checkF (P : Duo) :=
  ((sameF P).length == (if (sites true).contains (loc false P) then 1 else 0)) &&
    (front P).all (matched P)
def checkT (Q : Duo) :=
  (sameT Q).length == (if (sites false).contains (loc true Q) then 1 else 0)

def localPool (t : Bool) (i : Nat) := (if t then transposeList else forwardList).filter fun P => loc t P == i
def totalAt (i j : Nat) :=
  ((localPool false i).map fun P =>
    ((front P).filter fun Q => loc true Q == j).length).sum

theorem census :
    (pool false).all checkF ∧ (pool true).all checkT ∧
    (∀ i ∈ sites false, (localPool false i).length = 48) ∧
    (∀ j ∈ sites true, (localPool true j).length = 48) ∧
    (∀ i ∈ [0,2,5,6], totalAt i i = 48) ∧
    (∀ i ∈ [2,5,6,7], totalAt i (i-1) = 24) := by native_decide
#print axioms MC.Dual.census
end MC.Dual
