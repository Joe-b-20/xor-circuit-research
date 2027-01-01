import FoldFloor
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 190000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

/-- If a set contains the atoms and is closed under every addition
landing in the actual book, then it contains the whole book. -/
def closed (D Z : BitVec 16) :=
  atoms4.all (member Z) && keys.all (fun x => keys.all (fun y =>
    !(member Z x && member Z y && member D (x ^^^ y)) || member Z (x ^^^ y)))

def testSets : List (BitVec 16) := [0x7fff,0x7f7f,0x77ff,0x5fff,0x3fff]

def consistent (D : BitVec 16) :=
  testSets.all (fun e => let Z := e &&& D; !closed D Z || keys.all (fun x => !member D x || member Z x))

theorem allKeys : ∀ x : Nib, x ∈ keys := by decide

theorem has (p : Valid F) (m : x ∈ stage F) :
    member (book F 7) (nib 7 x) := by
  by_cases z : nib 7 x = 0
  · rw [z];exact List.all_eq_true.mp (fixes 7 (by decide) F p) 0 (by decide)
  rw [index,spreadEq (i:=7) (by decide) ((stageInfo p.fr).2.2.1 _ m 7 (by decide) z)]
  exact List.mem_cons_of_mem _ m


theorem closedData (Z D : BitVec 16) (h : closed D Z) :
    (∀ i ∈ atoms4, member Z i) ∧
    (∀ u v : Nib, member Z u → member Z v → member D (u ^^^ v) → member Z (u ^^^ v)) := by
  simp only [closed,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true] at h
  refine ⟨h.1,?_⟩
  intro u v a b c
  have y := h.2 u (allKeys u) v (allKeys v)
  simpa only [a,b,c,Bool.and_true,Bool.not_true,Bool.false_eq_true,false_or] using y

theorem coverStep (p : Valid F) (Z : BitVec 16) (h : closed (book F 7) Z) (x : Mask)
    (m : x ∈ stage F) : member Z (nib 7 x) := by
  obtain ⟨a,k⟩ := closedData Z (book F 7) h
  have small : inputs.all (fun y => atoms4.contains (nib 7 y)) := by native_decide
  have table (y) (h : y ∈ inputs) := List.contains_iff_mem.mp (List.all_eq_true.mp small y h)
  let V := fun z => z ∈ stage F → member Z (nib 7 z) = true
  have start : ∀ y ∈ inputs, Leads F y x → V y :=
    fun y u _ _ => a (nib 7 y) (table y u)
  have step : ∀ g ∈ F, V g.1 → V g.2 → V (val g) := by
    intro g y l r z
    obtain ⟨c,d⟩ := (stageInfo p.fr).2.2.2.1 g y z
    have v := has p z
    have eq : nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 := nibXor 7 g.1 g.2
    rw [eq] at v ⊢
    exact k (nib 7 g.1) (nib 7 g.2) (l c) (r d) v
  exact ancestors (P:=V) p.ok.1 start step ((stageInfo p.fr).2.1 m) m

theorem closedCover (p : Valid F) (Z : BitVec 16) (h : closed (book F 7) Z) :
    ∀ u, member (book F 7) u → member Z u := by
  have zero := (closedData Z (book F 7) h).1 0 (by decide)
  intro u z
  have eq : nib 7 (Replay.spread 7 u) = u :=
    (show ∀ u : Nib, nib 7 (Replay.spread 7 u) = u by native_decide) u
  rw [←eq]
  rcases List.mem_cons.mp ((index F 7 u).mp z) with y|y
  · rw [y,show nib 7 0 = 0 from nib0 7];exact zero
  exact coverStep p Z h _ y


theorem bookCheck (p : Valid F) : consistent (book F 7) := by
  unfold consistent
  refine List.all_eq_true.mpr ?_
  intro e _
  let Z := e &&& book F 7
  change (!closed (book F 7) Z || keys.all (fun x => !member (book F 7) x || member Z x)) = true
  refine Bool.or_eq_true_iff.mpr ?_
  by_cases h : closed (book F 7) Z
  case neg => exact .inl (by simp [h])
  right;refine List.all_eq_true.mpr ?_
  intro u _
  by_cases z : member (book F 7) u
  · exact Bool.or_eq_true_iff.mpr (.inr (closedCover p Z h u z))
  simp [z]

/-- Normalize the distinguished pair to the first two byte positions. -/
def rotate (u : Nib) (k : Nat) : Nib := u.rotateLeft k
def renumber (D : BitVec 16) (k : Nat) : BitVec 16 :=
  BitVec.ofBoolListLE (keys.map fun u => member D (rotate u k))

def choices : List (BitVec 16) :=
  [0x853f,0x85bf,0x8d3f,0xa53f,0xc53f,0xc93f,0xa59f,0xa57f,
   0x8dbf,0xa5bf,0xc5bf,0xc73f,0xcb3f,0xad3f,0xcd3f,0xe53f,
   0xa5df,0xa5ff,0xadbf,0xcdbf,0xe5bf,0xcf3f,0xed3f,0xedbf]

def rareCase (D : BitVec 16) (u : Nib) :=
  member D 15 && !member D (u ^^^ 15) &&
    (List.range 4).any (fun k => rotate 3 k == u && choices.contains (renumber D k))

theorem listCheck : choices.Nodup ∧ choices.length = 24 ∧
    (∀ D : BitVec 16, atoms4.all (member D) → ∀ u : Nib, member D u → u ≠ 0 →
      (∀ f : Nib, dot f u → 10 ≤ (extra D u f).length + damage true f) →
      consistent D → rareCase D u) := by native_decide

theorem restrict (p : Valid F) (z : special F r) :
    ∃ T, Line F r 7 T ∧ T ∈ stage F ∧ stripe 7 ∈ stage F ∧ T ^^^ stripe 7 ∉ stage F ∧
      ∃ k ∈ List.range 4, rotate 3 k = nib 7 T ∧ renumber (book F 7) k ∈ choices := by
  obtain ⟨T,h,_,_,_,cost,_⟩ := z
  have w := has p h.st
  have n : nib 7 T ≠ 0 := by
    intro a;have e := spreadEq h.pos h.lane;rw [a] at e
    exact h.ne (e.symm.trans (by decide))
  have v := listCheck.2.2 (book F 7) (fixes 7 h.pos F p) (nib 7 T) w n cost (bookCheck p)
  simp only [rareCase,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
    List.contains_iff_mem,beq_iff_eq] at v
  obtain ⟨⟨l,k⟩,c⟩ := v
  have a : Replay.spread 7 15 = stripe 7 := by decide
  have e := (index F 7 15).mp l;rw [a] at e
  refine ⟨T,h,h.st,(List.mem_cons.mp e).resolve_left (by decide),?_,c⟩
  intro y
  have u : member (book F 7) (nib 7 T ^^^ 15) := by
    rw [index,spreadXor 7 h.pos,spreadEq h.pos h.lane,a];exact List.mem_cons_of_mem _ y
  rw [k] at u;contradiction

end
end MC.Cut.Strip.Fold
