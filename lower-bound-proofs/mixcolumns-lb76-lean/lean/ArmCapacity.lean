import ArmDemand
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 4000000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {e a : Int}

private theorem permSum {A B : List Nat} (p : A.Perm B) : A.sum = B.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap x y l => simp only [List.sum_cons];omega
  | trans _ _ i j => exact i.trans j

theorem subCost {α : Type} [DecidableEq α] {A B : List α}
    (nd : A.Nodup) (s : A ⊆ B) (f : α → Nat) :
    (A.map f).sum ≤ (B.map f).sum := by
  induction A generalizing B with
  | nil => simp
  | cons x A ih =>
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    obtain ⟨m,r⟩ := List.cons_subset.mp s
    have g : A ⊆ B.erase x := fun y u => (List.mem_erase_of_ne
      (show y ≠ x from fun h => n (h ▸ u))).mpr (r u)
    rw [permSum ((List.perm_cons_erase m).map f),List.map_cons,List.map_cons,
      List.sum_cons,List.sum_cons]
    exact Nat.add_le_add_left (ih d g) _

def uses (B : Word) (L : Bundle) := (B.filter L.flatten.contains).length

def cost (t : Bool) (H B : Word) := (H.map fun h => uses B (bucket t h)).sum

theorem exchange (t : Bool) (H B : Word) :
    cost t H B = (B.map (need t H)).sum := by
  induction H with
  | nil =>
    unfold cost
    simp only [List.map_nil,List.sum_nil]
    induction B <;> simp_all [need]
  | cons h H ih =>
    change uses B (bucket t h) + cost t H B = _
    rw [ih]
    clear ih
    induction B with
    | nil => simp [uses]
    | cons x B j =>
      have g : need t (h::H) x = (if (bucket t h).flatten.contains x then 1 else 0) + need t H x := by
        unfold need
        rw [List.filter_cons]
        split <;> simp [Nat.add_comm]
      simp only [List.map_cons,List.sum_cons,g]
      unfold uses at j ⊢
      rw [List.filter_cons]
      split <;> (try rw [List.length_cons]) <;> omega

theorem capacity (p : Duality t F T U) {B : Word} (nd : B.Nodup) (s : B ⊆ core t) :
    cost t (rich t F) B ≤ 2*B.length + overflowAt t F := by
  have r := subCost nd s (spill F)
  rw [exchange]
  apply Nat.le_trans _ (Nat.add_le_add_left r (2*B.length))
  clear nd s r
  induction B with
  | nil => simp
  | cons x B ih =>
    have q := bound p x
    simp only [List.map_cons,List.sum_cons,List.length_cons,spill] at ih ⊢
    omega

/-- The two directions draw on a common budget of three occurrences per
matched pair, plus its exact excess. -/
theorem jointCapacity (h : Stable F T e a) {B : Board} (nd : B.Nodup) (s : B ⊆ boundaryPairs) :
    cost false (rich false F) (primary B) + cost true (rich true T) (Reverse.side B) ≤
      3*B.length + (overflowAt false F + overflowAt true T) := by
  obtain ⟨_,_,p,q⟩ := paired h
  rw [exchange,exchange,(Matching.counts h).2]
  apply Nat.le_trans _ (Nat.add_le_add_left (subCost nd s (lost F T)) (3*B.length))
  clear nd s
  unfold primary Reverse.side
  induction B with
  | nil => simp
  | cons x B ih =>
    have i := bound p x.1
    have j := bound q x.2
    simp only [List.map_cons,List.sum_cons,List.length_cons,lost,jointDegree] at ih ⊢
    omega
#print axioms MC.Demand.jointCapacity
end MC.Demand
