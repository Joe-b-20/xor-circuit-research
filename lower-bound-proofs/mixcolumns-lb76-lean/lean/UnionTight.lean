import UnionChoice
namespace MC.Footprint
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 2000000
set_option maxRecDepth 6600
variable {F T : List Gate} {t : Bool} {U : Word} {α : Type} [DecidableEq α]

theorem permOfLen {W V : List α} (d : W.Nodup) (s : W ⊆ V) (n : V.length ≤ W.length) :
    W.Perm V := by
  induction W generalizing V with
  | nil => have e := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero n);rw [e]
  | cons x W ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp s
    obtain ⟨u,v⟩ := List.nodup_cons.mp d
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨a,ih v ?_ ?_⟩
    · intro z h
      exact (List.mem_erase_of_ne (a:=z) (b:=x) (fun e => u (e ▸ h))).mpr (b h)
    rw [List.length_erase_of_mem a]
    rw [List.length_cons] at n;omega

namespace Code
def produced (C : Code α) (T : List Gate) :=
  (T.filter C.mix).map (fun g => C.key (val g))

theorem includes (C : Code α) {s : Bool} (r : Run s T) {W : List α} (w : C.New s W) :
    W ⊆ C.produced T := by
  intro z m
  obtain ⟨x,i,rfl⟩ := List.mem_map.mp (w.2.1 m)
  exact C.first r.1 (r.2 (List.mem_append.mpr (.inr i))) (fun e => w.2.2.1 (e ▸ m)) (w.2.2.2 _ m)

/-- A list of additional distinct nonzero patterns found anywhere
inside the opposite program is charged in full. -/
theorem extra (C : Code α) (p : Duality t F T U) {W D : List α} (w : C.New (!t) W)
    (nd : (D ++ W).Nodup) (extra : ∀ z ∈ D, z ∈ (wires T).map C.key ∧
      z ≠ C.blank ∧ z ∉ inputs.map C.key) :
    C.outs (!t) + 2*C.erased T + W.length + D.length ≤ mass (!t) T C.lit + C.ins := by
  have u : D ++ W ⊆ C.produced T := by
    intro z m
    rcases List.mem_append.mp m with i|i
    · obtain ⟨a,b,c⟩ := extra z i
      obtain ⟨x,l,rfl⟩ := List.mem_map.mp a
      exact C.first p.dual.1 l b c
    exact C.includes p.dual w i
  have e := subLen nd u
  rw [List.length_append,produced,List.length_map] at e
  rw [C.ledger p];unfold mixed;omega

structure Exact (C : Code α) (T : List Gate) (W : List α) : Prop where
  noErase : ∀ g ∈ T, C.erase g = false
  unique : (C.produced T).Perm W
  all : ∀ z ∈ wires T, C.key z = C.blank ∨ C.key z ∈ inputs.map C.key ∨ C.key z ∈ W

theorem equality (C : Code α) (p : Duality t F T U) {W : List α} (w : C.New (!t) W)
    (h : mass (!t) T C.lit + C.ins ≤ C.outs (!t) + W.length) : C.Exact T W := by
  have k := C.need p.dual w
  rw [C.ledger p] at h
  have perm : (C.produced T).Perm W := by
    apply List.Perm.symm
    apply permOfLen w.1 (C.includes p.dual w)
    rw [produced,List.length_map];unfold mixed at k h;omega
  refine ⟨?_,perm,?_⟩
  · have n : C.erased T = 0 := by omega
    have v := List.eq_nil_of_length_eq_zero n
    intro g m
    exact Bool.eq_false_iff.mpr (List.filter_eq_nil_iff.mp v _ m)
  intro z i
  by_cases b : C.key z = C.blank
  · exact Or.inl b
  by_cases c : C.key z ∈ inputs.map C.key
  · exact Or.inr (.inl c)
  exact Or.inr (.inr (perm.subset (C.first p.dual.1 i b c)))
end Code
#print axioms MC.Footprint.Code.equality
end MC.Footprint
