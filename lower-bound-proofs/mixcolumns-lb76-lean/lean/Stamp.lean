import Saturation
namespace MC.PrivateHelper
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 15000000
set_option maxRecDepth 9000

/-- For a mask whose set bits are in one lane, shift the lane in the
direction of MixColumns. The function is defined even off this domain.
The finite lemma only needs one successful choice at each saturation. -/
def stamp (t : Bool) (h : Mask) : Word :=
  let j := (Nat.log2 h.toNat + (if t then 7 else 1)) % 8
  reduceWord ((List.range 4).flatMap fun i => [unit (8*i+j),(rows t)[8*i+j]!])

abbrev Pick := Mask × Bundle
abbrev Index := Std.HashMap Mask (List Pick)

def tagged (t : Bool) :=
  let L := (candidates t).flatMap fun p =>
    (core t).map fun b => (p.1 ^^^ b,(p.1,p.2.map (insertBit b)))
  L.foldl (fun (M : Index) p =>
    M.insert p.1 (p.2::M[p.1]?.getD [])) ∅

theorem taggedEntry {t : Bool} {h b : Mask} {L : Bundle}
    (c : (h,L) ∈ candidates t) (m : b ∈ core t) :
    ((h,L.map (insertBit b))) ∈ ((tagged t)[h ^^^ b]?).getD [] := by
  let supply := (candidates t).flatMap fun p =>
    (core t).map fun b => (p.1 ^^^ b,(p.1,p.2.map (insertBit b)))
  have a : (h ^^^ b,(h,L.map (insertBit b))) ∈ supply :=
    List.mem_flatMap.mpr ⟨_,c,List.mem_map.mpr ⟨b,m,rfl⟩⟩
  let step (M : Index) (p : Mask × Pick) := M.insert p.1 (p.2::M[p.1]?.getD [])
  have f (S : List (Mask × Pick)) (M : Index)
      (q : (h ^^^ b,(h,L.map (insertBit b))) ∈ S ∨ (h,L.map (insertBit b)) ∈ (M[h ^^^ b]?).getD []) :
      (h,L.map (insertBit b)) ∈ ((S.foldl step M)[h ^^^ b]?).getD [] := by
    induction S generalizing M with
    | nil => simpa using q
    | cons p S ih =>
      apply ih
      rw [List.mem_cons] at q
      rcases q with (e|i)|j
      · subst p;right;simp [step]
      · exact .inl i
      right
      by_cases e : p.1 = h ^^^ b
      · simp [step,e,j]
      · simpa [step,Std.HashMap.getElem?_insert,e,Ne.symm e] using j
  exact f supply ∅ (.inl a)


def select (S : List Pick) (k : Nat) : List Pick :=
  S.flatMap fun p => (choices [p.2] k).map (fun C => (p.1,C))

def routeAny (W : List Word) (A B C : Bundle) :=
  routeB W A B C || routeB W A C B || routeB W B C A

def directs (t : Bool) (h : Mask) (A B C : Bundle) := routeAny [stamp t h] A B C

def test (t : Bool) (S : List Pick) :=
  let P := select S 2
  let T := select S 3
  (T.all fun A => P.all fun B => !(decide (A.2 ++ B.2).Nodup) ||
    routeA [stamp t B.1] A.2 B.2) &&
  (P.all fun A => P.all fun B => !(decide (A.2 ++ B.2).Nodup) ||
    P.all fun C => !(decide (A.2 ++ B.2 ++ C.2).Nodup) ||
      (reduceWord (A.2 ++ B.2 ++ C.2).flatten).isEmpty ||
      directs t A.1 A.2 B.2 C.2 || directs t B.1 A.2 B.2 C.2 || directs t C.1 A.2 B.2 C.2)

def works (t : Bool) := (tagged t).toList.all fun p => test t p.2

end MC.PrivateHelper
