import PieceSound
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000

abbrev Family := List Word
structure Free (t : Bool) (R : Family) : Prop where
  nd : R.flatten.Nodup
  sub : R.flatten ⊆ core t
  good : ∀ W ∈ R, xx W = 0 ∧ 0 < W.length

def ticket (t : Bool) (W : Word) : Item := (code t W,12-W.length)
variable {t : Bool} {R : Family} {W : Word}

theorem Free.head (v : Free t (W::R)) :
    W.Nodup ∧ W ⊆ core t ∧ (∀ x ∈ W, ∀ y ∈ R.flatten, x ≠ y) ∧ Free t R := by
  obtain ⟨a,b,c⟩ := v
  rw [List.flatten_cons] at a b
  obtain ⟨i,j,k⟩ := List.nodup_append.mp a
  obtain ⟨s,u⟩ := List.append_subset.mp b
  exact ⟨i,s,k,j,u,fun _ h => c _ (List.mem_cons_of_mem _ h)⟩

theorem Free.first (v : Free t R) (k : Nat) : Free t (R.take k) := by
  have eq := congrArg List.flatten (List.take_append_drop k R)
  rw [List.flatten_append] at eq
  have n := v.nd
  have s := v.sub
  rw [← eq] at n s
  exact ⟨(List.nodup_append.mp n).1,(List.append_subset.mp s).1,
    fun _ m => v.good _ (List.mem_of_mem_take m)⟩

theorem Free.items (v : Free t R) :
    (R.map (ticket t)).Pairwise Separate ∧
    (∀ a ∈ R.map (ticket t), 0 < a.2 → a ∈ pool t) ∧
    12*R.length ≤ credit (R.map (ticket t)) + R.flatten.length := by
  induction R with
  | nil => simp [credit]
  | cons W R ih =>
    obtain ⟨n,s,k,u⟩ := v.head
    obtain ⟨z,l⟩ := v.good W List.mem_cons_self
    obtain ⟨a,b,c⟩ := ih u
    rw [List.map_cons,List.pairwise_cons]
    refine ⟨⟨?_,a⟩,?_,?_⟩
    · intro y m
      obtain ⟨Y,j,rfl⟩ := List.mem_map.mp m
      have f : Y ⊆ R.flatten := fun _ o => List.mem_flatten.mpr ⟨Y,j,o⟩
      have h := disjointCode s (B := Y) (fun _ i => u.sub (f i))
        (fun _ i _ e => k _ i _ (f e))
      refine ⟨?_,beq_iff_eq.mpr h⟩
      intro e
      have eq : code t W = code t Y := congrArg Prod.fst e
      have r : code t W = 0 := by rw [← eq] at h;bv_decide
      have d := weightCode n s
      rw [r,show weight 0 = 0 by decide +kernel] at d
      omega
    · intro y m o
      rcases List.mem_cons.mp m with rfl|j
      · change 0 < 12-W.length at o
        exact entry n s z l (by omega)
      exact b y j o
    · rw [show credit (ticket t W::R.map (ticket t)) =
          (12-W.length)+credit (R.map (ticket t)) by simp [credit,ticket],
        List.flatten_cons,List.length_append,List.length_cons]; omega

theorem Free.check (v : Free t R) (k : R.length = 9) :
    possible 9 44 (pool t) = true := by
  obtain ⟨j,b,c⟩ := v.items
  have h := subLen v.nd (fun _ m => v.sub m)
  rw [(flagTest t).2.1] at h
  exact finds (ranked t) j b (by simp [k]) (by omega)

#print axioms MC.Pieces.Free.check
end MC.Pieces
