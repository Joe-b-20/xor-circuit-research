import DropRepair
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {s k u v : Nat} {P Q : Bundle.Plan}
variable {I J : Word} {G : List Gate}

def missing (J : Word) (G : List Gate) := (G.filter fun g => !J.contains (val g)).length

/-- Extend the stage only for new outputs. The fixed list J may be
any subset of the initial stage. -/
theorem extendNew (b : Build [] P) (a : I ⊆ top P) (w : readyList I G) (j : J ⊆ top P) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ G.map val ++ I ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + missing J G := by
  induction G generalizing I P with
  | nil => exact ⟨P,b,stays _,a,by simp [missing]⟩
  | cons g G ih =>
    simp only [readyList,Bool.and_eq_true,List.contains_iff_mem] at w
    obtain ⟨⟨⟨l,r⟩,h⟩,u⟩ := w
    have one : ∃ R, Build [] R ∧ Extends P R ∧ val g ∈ top R ∧
        Bundle.totalCost R ≤ Bundle.totalCost P + (if J.contains (val g) then 0 else 1) := by
      split
      next e => exact ⟨P,b,stays _,j (List.contains_iff_mem.mp e),by omega⟩
      exact b.extendBase (a l) (a r) h
    obtain ⟨R,d,e,v,t⟩ := one
    have k : val g :: I ⊆ top R := List.cons_subset.mpr ⟨v,fun _ m => e.base (a m)⟩
    obtain ⟨Q,c,f,o,cap⟩ := ih d k u (j.trans e.base)
    refine ⟨Q,c,grow e f,?_,?_⟩
    · intro x m
      rw [List.map_cons,List.cons_append] at m
      rcases List.mem_cons.mp m with rfl|m
      · exact f.base v
      exact o (List.mem_append.mpr ((List.mem_append.mp m).imp_right
        fun n => List.mem_cons_of_mem _ n))
    · cases h : J.contains (val g) <;>
        simp only [missing,List.filter_cons,h,Bool.not_false,Bool.not_true,Bool.false_eq_true,
          ↓reduceIte,List.length_cons] at t cap ⊢ <;> omega

theorem restoreIdExact (b : Build [] P) (op : options s u v) (ek : k = shared s u v)
    (out : ∀ i ∈ positions, ∀ x ∈ primary (col i), trim s k i (id x) ∈ Bundle.stock P i) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Paid Q id ∧ Bundle.totalCost Q ≤
      Bundle.totalCost P + missing (top P) (plan s k) + (positions.map (needed s)).sum := by
  obtain ⟨r,_,h⟩ := planCheck _ (eligible op ek)
  obtain ⟨Q,c,l,y,w⟩ := extendNew b (inputTop b) (G:=plan s k) r (List.Subset.refl _)
  have add (i) (a : i ∈ positions) (e : block i = s) (x) (m : x ∈ primary (col i)) :
      id x &&& stripe k ∈ top Q := y (List.mem_append_left _ (h i a e x m))
  obtain ⟨R,z,v,q,w1⟩ := restoreAll c positions (List.Subset.refl _)
    (fun i a x m => l.store i (out i a x m)) add
  exact ⟨R,z,(grow l v).base,q,by omega⟩

theorem costTable (op : options s u v) (ek : k = shared s u v) :
    (plan s k).length + (positions.map (needed s)).sum ≤ (if s = 0 ∨ s = 3 then 12 else 10) :=
  (show ∀ c ∈ configs, (plan c.1 c.2).length + (positions.map (needed c.1)).sum ≤
    (if c.1 = 0 ∨ c.1 = 3 then 12 else 10) by native_decide) _ (eligible op ek)

theorem restoreId (b : Build [] P) (op : options s u v) (ek : k = shared s u v)
    (out : ∀ i ∈ positions, ∀ x ∈ primary (col i), trim s k i (id x) ∈ Bundle.stock P i) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Paid Q id ∧ Bundle.totalCost Q ≤
      Bundle.totalCost P + (if s = 0 ∨ s = 3 then 12 else 10) := by
  obtain ⟨Q,c,l,h,w⟩ := restoreIdExact b op ek out
  have m : missing (top P) (plan s k) ≤ (plan s k).length := List.length_filter_le _ _
  have n := costTable op ek
  exact ⟨Q,c,l,h,by omega⟩

theorem knownLower (m : ∃ x ∈ G.map val, x ∈ J) : missing J G + 1 ≤ G.length := by
  obtain ⟨x,y,t⟩ := m
  obtain ⟨g,l,rfl⟩ := List.mem_map.mp y
  induction G with
  | nil => contradiction
  | cons h G ih =>
    rcases List.mem_cons.mp l with rfl|v
    · have u := List.contains_iff_mem.mpr t
      unfold missing
      rw [List.filter_cons,u,Bool.not_true,if_neg (by decide),List.length_cons]
      exact Nat.add_le_add_right (List.length_filter_le _ _) _
    have q := ih v (List.mem_map_of_mem v)
    unfold missing at q ⊢
    rw [List.filter_cons,List.length_cons];split <;> simp only [List.length_cons] at * <;> omega

/-- One of the four adjacent masks already in the stage saves a repair
in either of the two paired blocks. -/
theorem restoreIdBonus (b : Build [] P) (op : options s u v) (ek : k = shared s u v)
    (out : ∀ i ∈ positions, ∀ x ∈ primary (col i), trim s k i (id x) ∈ Bundle.stock P i)
    (h : ∃ a ∈ ([3,6,9,12] : List Nib), spread k a ∈ top P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Paid Q id ∧ Bundle.totalCost Q ≤
      Bundle.totalCost P + (if s = 0 ∨ s = 3 then 11 else 10) := by
  by_cases paired : s = 0 ∨ s = 3
  · obtain ⟨Q,c,l,u,w⟩ := restoreIdExact b op ek out
    obtain ⟨a,m,z⟩ := h
    have e := (show ∀ c ∈ configs, c.1 = 0 ∨ c.1 = 3 →
        ∀ a ∈ ([3,6,9,12] : List Nib), spread c.2 a ∈ (plan c.1 c.2).map val by native_decide)
      _ (eligible op ek) paired _ m
    have j := knownLower (G:=plan s k) (J:=top P) ⟨_,e,z⟩
    have n := costTable op ek
    rw [if_pos paired] at n ⊢
    exact ⟨Q,c,l,u,by omega⟩
  simpa only [if_neg paired] using restoreId b op ek out

end
end MC.Cut.Strip.Fold.Triad.Drop
