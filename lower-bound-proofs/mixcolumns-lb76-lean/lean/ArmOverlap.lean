import ArmSplit
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2600000
set_option maxRecDepth 6400
variable {F T : List Gate} {t : Bool} {U : Word} {w v : Choice3}

/-- All possible pair labels, computed from the matrix and a mask only. -/
def common (t : Bool) (h k : Mask) :=
  let L := labelSet (bucket t k)
  (labelSet (bucket t h)).any L.contains

def possible (t : Bool) (h : Mask) (H : Word) := (H.filter (common t h)).length

def overlaps (t : Bool) : Word → Nat
  | [] => 0
  | h::H => possible t h H + overlaps t H

def intersection (d e : Test) : Test := fun z => d z && e z

theorem oneOverlap (p : Duality t F T U) (a : Valid t F w) (b : Valid t F v)
    (n : w.1 ≠ v.1) :
    mass (!t) T (intersection (check t w) (check t v)) ≤
      if common t w.1 v.1 then 1 else 0 := by
  split
  · exact Dual.overlap p a b n
  next bad =>
    rw [p.bill]
    have r : U.filter (intersection (check t w) (check t v)) = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro z m
      obtain ⟨i,j⟩ := List.mem_filter.mp m
      obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp j
      obtain ⟨e,rep,l,k⟩ := commonLabel p a b n i x y
      exact bad (List.any_eq_true.mpr ⟨e,marked a rep l,List.contains_iff_mem.mpr (marked b rep k)⟩)
    rw [r];exact Nat.le_refl _

private theorem unionCost (p : Duality t F T U) (d f g : Test) :
    mass (!t) T (intersection d (Dual.diff f g)) ≤
      mass (!t) T (intersection d f) + mass (!t) T (intersection d g) := by
  rw [p.bill,p.bill,p.bill]
  clear p
  induction U with
  | nil => simp
  | cons x U ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    have eq : intersection d (Dual.diff f g) x = ((d x && f x) ^^ (d x && g x)) := by
      unfold intersection Dual.diff;cases d x <;> simp
    rw [eq]
    cases i : d x <;> cases j : f x <;> cases k : g x <;>
      simp only [intersection,i,j,k,Bool.and_true,Bool.false_and,Bool.true_and,Bool.xor_true,
        Bool.xor_false,Bool.not_true,Bool.not_false,if_true,Bool.false_eq_true,if_false,List.length_cons] <;>
      omega

theorem manyOverlap (p : Duality t F T U) (a : Valid t F w) (L : List Choice3)
    (n : w.1 ∉ L.map Prod.fst) (ok : ∀ v ∈ L, Valid t F v) :
    mass (!t) T (intersection (check t w) (Dual.combine t L)) ≤ possible t w.1 (L.map Prod.fst) := by
  induction L with
  | nil =>
    rw [p.bill]
    simp [intersection,Dual.combine,possible]
  | cons v L ih =>
    rw [List.map_cons,List.mem_cons,not_or] at n
    have r := ih n.2 (fun u i => ok u (List.mem_cons_of_mem _ i))
    have s := oneOverlap p a (ok v List.mem_cons_self) n.1
    have o := unionCost p (check t w) (check t v) (Dual.combine t L)
    change mass (!t) T (intersection (check t w) (Dual.diff (check t v) (Dual.combine t L))) ≤ _
    unfold possible at r ⊢
    rw [List.map_cons,List.filter_cons]
    by_cases e : common t w.1 v.1 = true <;> simp [e] at s ⊢ <;> omega

/-- Global charge for any selection of repeated helpers. A pair is charged
only when the two masks admit a common two-boundary label. -/
theorem combined (p : Duality t F T U) (L : List Choice3)
    (nd : (L.map Prod.fst).Nodup) (ok : ∀ w ∈ L, Valid t F w) :
    let d := mass (!t) T (Dual.combine t L)
    4*L.length ≤ d + 2*overlaps t (L.map Prod.fst) ∧ d ≤ 4*L.length := by
  induction L with
  | nil => rw [show Dual.combine t [] = fun _ => false from rfl];simp [p.bill]
  | cons w L ih =>
    obtain ⟨n,q⟩ := List.nodup_cons.mp nd
    have a := ok w List.mem_cons_self
    have b := fun u i => ok u (List.mem_cons_of_mem _ i)
    have r := ih q b
    have l := manyOverlap p a L n b
    have h := splitMass p (check t w) (Dual.combine t L)
    have m : mass (!t) T (check t w) = 4 := Active.bill p a
    change mass (!t) T (check t w) + mass (!t) T (Dual.combine t L) =
      mass (!t) T (Dual.combine t (w::L)) + 2*mass (!t) T (intersection (check t w) (Dual.combine t L)) at h
    dsimp only at r ⊢
    rw [List.map_cons,overlaps,List.length_cons]
    omega

theorem exactCost (p : Duality t F T U) (L : List Choice3)
    (nd : (L.map Prod.fst).Nodup) (ok : ∀ w ∈ L, Valid t F w)
    (z : overlaps t (L.map Prod.fst) = 0) : mass (!t) T (Dual.combine t L) = 4*L.length := by
  have b := combined p L nd ok
  dsimp only at b
  omega
#print axioms MC.Demand.combined
#print axioms MC.Demand.exactCost
end MC.Demand
