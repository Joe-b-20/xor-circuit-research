import LensFocus
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

/-- An allocation leaves one use of each shared gate free. It gives
priority to any use in an unaffected block. This use, if any, is unique. -/
def allocate (F : List Gate) (g : Gate) : List Nat :=
  let L := usesAt F g
  let C := L.filter fun i => decide (¬crosses F (block i))
  if C = [] then L.drop 1 else L.filter fun i => decide (crosses F (block i))

theorem allocated (p : Valid F) (m : g ∈ F) :
    (allocate F g).length = extraAt F g ∧
    ∀ i ∈ allocate F g, i ∈ usesAt F g ∧ block i ∈ affected F := by
  let X := usesAt F g
  let C := X.filter fun i => decide (¬crosses F (block i))
  have a : C.length ≤ 1 := atMostOne p m
  have b : extraAt F g = X.length - 1 := by
    by_cases n : val g ∈ stage F
    · have z : X = [] := by
        apply List.filter_eq_nil_iff.mpr;intro j _ v
        simp [privateAt,(boxInfo _ j F).1 n] at v
      change (retained F g + X.length) - 1 = _
      rw [z,retained,if_pos n];rfl
    rw [extraAt,weightAt,retained,if_neg n,Nat.zero_add]
  have add (i) (s : i ∈ X) (h : crosses F (block i)) : block i ∈ affected F :=
    List.mem_filter.mpr ⟨blockMem (List.mem_filter.mp s).1,decide_eq_true h⟩
  change ((if C = [] then X.drop 1 else X.filter fun i => decide (crosses F (block i))).length =
    extraAt F g) ∧ _
  constructor
  · rw [b];split
    · rw [List.length_drop]
    next e =>
      have y : C.length = 1 := by have := List.length_pos_iff.mpr e;omega
      have z : C.length + (X.filter fun i => decide (crosses F (block i))).length = X.length := by
        unfold C
        generalize X = L
        induction L with
        | nil => simp
        | cons i L ih =>
          rw [List.filter_cons,List.filter_cons,List.length_cons]
          by_cases v : crosses F (block i)
          · rw [if_neg (fun o => (of_decide_eq_true o : ¬crosses F (block i)) v),if_pos (decide_eq_true v),List.length_cons];omega
          rw [if_pos (decide_eq_true v),if_neg (fun o => v (of_decide_eq_true o)),List.length_cons];omega
      omega
  intro i d
  change i ∈ (if C = [] then X.drop 1 else X.filter fun i => decide (crosses F (block i))) at d
  split at d
  next e =>
    have r : i ∈ X := List.mem_of_mem_drop d
    refine ⟨r,add _ r ?_⟩
    apply Classical.byContradiction;intro n
    have z : i ∈ C := List.mem_filter.mpr ⟨r,decide_eq_true n⟩
    rw [e] at z;contradiction
  obtain ⟨x,y⟩ := List.mem_filter.mp d
  exact ⟨x,add _ x (of_decide_eq_true y)⟩

def charges (F : List Gate) := F.flatMap fun g => (allocate F g).map block
def frequency (F : List Gate) (r : Nat) := ((charges F).filter fun k => k == r).length

theorem itemize (p : Valid F) : (charges F).length = repeats F ∧ charges F ⊆ affected F := by
  suffices ∀ G : List Gate, G ⊆ F →
      (G.flatMap fun g => (allocate F g).map block).length = (G.map (extraAt F)).sum ∧
      G.flatMap (fun g => (allocate F g).map block) ⊆ affected F from this _ (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    intro y
    obtain ⟨m,s⟩ := List.cons_subset.mp y
    obtain ⟨a,b⟩ := ih s
    rw [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,List.length_map,
      (allocated p m).1,a]
    refine ⟨rfl,?_⟩
    intro x v
    rcases List.mem_append.mp v with l|l
    · obtain ⟨i,d,rfl⟩ := List.mem_map.mp l
      exact ((allocated p m).2 i d).2
    exact b l

theorem sumFrequency (p : Valid F) : (blocks.map (frequency F)).sum = repeats F := by
  obtain ⟨a,b⟩ := itemize p
  have q : charges F ⊆ blocks := fun _ m => (List.mem_filter.mp (b m)).1
  rw [←a]
  unfold frequency
  generalize charges F = L at q ⊢
  induction L with
  | nil => simp [blocks]
  | cons r L ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp q
    have z := ih s
    rw [List.length_cons,←z]
    simp only [blocks,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,List.filter_cons]
    simp [blocks] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp <;> omega

theorem overloaded (p : Valid F) (s : F.length ≤ 87) :
    ∃ r ∈ affected F, 3 ≤ frequency F r ∧ lostIn F r none < frequency F r := by
  have a : ∃ r ∈ blocks, creditAt F r < frequency F r := by
    apply Classical.byContradiction;intro v
    have h (L : List Nat) (s : L ⊆ blocks) :
        (L.map (frequency F)).sum ≤ (L.map (creditAt F)).sum := by
      induction L with
      | nil => simp
      | cons r L ih =>
        obtain ⟨m,t⟩ := List.cons_subset.mp s
        have u : frequency F r ≤ creditAt F r := Nat.le_of_not_gt fun l => v ⟨r,m,l⟩
        rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
        exact Nat.add_le_add u (ih t)
    have k := h blocks (List.Subset.refl _)
    rw [sumFrequency p] at k
    have y := physical p;unfold discount at y;omega
  obtain ⟨r,m,b⟩ := a
  have u : 0 < frequency F r := by omega
  obtain ⟨k,t⟩ := List.exists_mem_of_length_pos u
  obtain ⟨k1,k2⟩ := List.mem_filter.mp t
  have z : k = r := beq_iff_eq.mp k2
  subst k
  have q := (itemize p).2 k1
  have e := of_decide_eq_true (List.mem_filter.mp q).2
  rw [creditAt,if_pos e] at b
  exact ⟨r,q,by omega,by omega⟩

theorem allBlocks88 (p : Valid F)
    (h : ∀ r ∈ affected F, frequency F r ≤ 2 ∨ frequency F r ≤ lostIn F r none) :
    88 ≤ F.length := by
  apply Nat.le_of_not_gt;intro v
  obtain ⟨r,m,a,b⟩ := overloaded p (by omega)
  have := h _ m;omega
#print axioms overloaded
#print axioms allBlocks88

end
end MC.Cut.Strip.Lens
