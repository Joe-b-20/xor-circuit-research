import Route87
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical

/-- An occurrence at 1 or 4 can instead be counted at the preceding position
when it is built entirely within the enlarged set of sources. -/
def place (F : List Gate) (x : Mask) (j : Nat) :=
  if dropHigh j ∧ x ∈ box (stage F) j F then j-1 else j

def usesAt (F : List Gate) (g : Gate) := positions.filter fun j => privateAt F j g

def foreign (F : List Gate) (g : Gate) :=
  positions.filter fun i => decide (path F i (val g) ∧ ¬Confined F i (val g))

theorem placeOf (u : i ∈ usesAt F g) :
    ∃ j ∈ positions, path F j (val g) ∧ place F (val g) j = i := by
  obtain ⟨h,y⟩ := List.mem_filter.mp u
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp y
  have k : val g ∉ box (stage F) i F := by simpa using r
  rcases of_decide_eq_true l with a|⟨b,c,d⟩
  · exact ⟨i,h,a,by simp [place,k]⟩
  exact ⟨i+1,by rcases b with rfl|rfl <;> decide,c,by
    rw [place,if_pos ⟨by rcases b with rfl|rfl <;> decide,d⟩];omega⟩

theorem geometry2 : ∀ i ∈ positions, ∀ j ∈ positions, i < j →
    ((positions.any fun k => inputs.all fun x => !common i j x || (x &&& stripe k) == x) ||
      ((i == 0 && j == 1) || (i == 3 && j == 4))) = true := by native_decide

theorem oneWay (p : Valid F) (m : x ∈ wires F) (n : x ∉ stage F)
    (s : i ∈ positions) (t : j ∈ positions) (lt : i < j)
    (a : Confined F i x) (b : Confined F j x) : place F x i = place F x j := by
  have both (y) (u : y ∈ inputs) (v : Leads F y x) : common i j y :=
    Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr (a _ u v),List.contains_iff_mem.mpr (b _ u v)⟩
  rcases Bool.or_eq_true_iff.mp (geometry2 _ s _ t lt) with l|d
  · obtain ⟨k,o,e⟩ := List.any_eq_true.mp l
    have q : x ∈ stage F ∧ x &&& stripe k = x := by
      apply ancestors (P:=fun y => y ∈ stage F ∧ y &&& stripe k = y) p.ok.1 _ _ m
      · intro y u v
        have h := List.all_eq_true.mp e _ u
        rw [both _ u v,Bool.not_true,Bool.false_or] at h
        exact ⟨(stageInfo p.fr).1 u,beq_iff_eq.mp h⟩
      intro g u h p1
      have z : val g &&& stripe k = val g := by
        have y := h.2;have v := p1.2
        unfold val;bv_decide
      exact ⟨keepAll u h.1 p1.1 (laneOf o z) p.ok.1 p.fr,z⟩
    exact (n q.1).elim
  have h := confinedPair p.ok.1 p.fr m s t lt a b
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at d
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp [place,dropHigh,h]

theorem onlyOnePlace (p : Valid F) (m : x ∈ wires F) (n : x ∉ stage F)
    (s : i ∈ positions) (t : j ∈ positions)
    (a : Confined F i x) (b : Confined F j x) : place F x i = place F x j := by
  by_cases l : i < j
  · exact oneWay p m n s t l a b
  by_cases e : i = j
  · rw [e]
  exact (oneWay p m n t s (by omega) b a).symm

theorem perGate (p : Valid F) (m : g ∈ F) (n : val g ∉ stage F) :
    (usesAt F g).length ≤ 1 + (foreign F g).length := by
  have h : ∃ k, ∀ j ∈ positions, Confined F j (val g) → place F (val g) j = k := by
    by_cases v : ∃ i ∈ positions, Confined F i (val g)
    · obtain ⟨i,w,u⟩ := v
      exact ⟨place F (val g) i,fun _ l e => onlyOnePlace p (tailVal (List.mem_map_of_mem m)) n l w e u⟩
    exact ⟨0,fun j l e => (v ⟨j,l,e⟩).elim⟩
  obtain ⟨k,w⟩ := h
  have a : usesAt F g ⊆ k::(foreign F g).map (place F (val g)) := by
    intro i q
    obtain ⟨j,s,v,rfl⟩ := placeOf q
    by_cases b : Confined F j (val g)
    · exact List.mem_cons.mpr (.inl (w j s b))
    exact List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨s,decide_eq_true ⟨v,b⟩⟩))
  have y := subLen (show (usesAt F g).Nodup from (show positions.Nodup by decide).filter _)
    (ys:=k::(foreign F g).map (place F (val g))) (fun _ l => a l)
  rw [List.length_cons,List.length_map] at y;omega
end
end MC.Cut.Strip.Routes
