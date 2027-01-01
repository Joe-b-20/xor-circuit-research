import EndpointSupport
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {t : Bool} {F T : List Gate} {U V : Word} {e a : Int}

theorem pairedRate (t : Bool) (T : List Gate) :
    (pairedHeavy t T).length ≤ mass t T ev ∧
    ((pairedHeavy t T).length = mass t T ev →
      ∀ x ∈ wires T, oddMask x = false → 3 ≤ degreeAt T x →
        degreeAt T x = 3 ∧ x ∈ pairs (doubles t T)) := by
  unfold pairedHeavy mass
  generalize wires T = W
  induction W with
  | nil => simp
  | cons x W ih =>
    let a := ((W.filter ev).map (weight t T)).sum
    let b := (W.filter fun x => decide (3 ≤ degreeAt T x) &&
      (pairs (doubles t T)).contains x).length
    change b ≤ a ∧ (b = a → _) at ih
    have le := ih.1
    have even (h : x ∈ pairs (doubles t T)) : oddMask x = false := by
      obtain ⟨y,my,k⟩ := List.mem_flatMap.mp h
      obtain ⟨z,mz,rfl⟩ := List.mem_map.mp k
      rw [odd_additive _ _,boundary_odd t _ (List.mem_filter.mp my).1,
        boundary_odd t _ (List.mem_filter.mp mz).1]
      rfl
    rw [List.filter_cons,List.filter_cons]
    have fin (eq : b = a) (first : oddMask x = false → 3 ≤ degreeAt T x →
      degreeAt T x = 3 ∧ x ∈ pairs (doubles t T)) :
        ∀ y ∈ x::W, oddMask y = false → 3 ≤ degreeAt T y →
          degreeAt T y = 3 ∧ y ∈ pairs (doubles t T) := by
      intro y i
      rcases List.mem_cons.mp i with rfl|i
      · exact first
      exact ih.2 eq y i
    by_cases o : oddMask x = false
    · have out : x ∉ core t := fun m => by rw [boundary_odd _ _ m] at o;contradiction
      have q : weight t T x = degreeAt T x - 2 := by rw [weight,if_neg out]
      simp only [ev,o,Bool.not_false,if_true,List.map_cons,List.sum_cons,q,
        Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem]
      split
      next h =>
        simp only [List.length_cons]
        change b + 1 ≤ _ + a ∧ (b + 1 = _ + a → _)
        exact ⟨by omega,fun j => fin (by omega) (fun _ _ => ⟨by omega,h.2⟩)⟩
      change b ≤ _ + a ∧ (b = _ + a → _)
      exact ⟨by omega,fun j => fin (by omega) (by intros;omega)⟩
    have np : x ∉ pairs (doubles t T) := fun i => o (even i)
    have u : (pairs ((core t).filter fun y => degreeAt T y == 2)).contains x = false :=
      Bool.eq_false_iff.mpr (fun h => np (List.contains_iff_mem.mp h))
    have no : ev x = false := by cases m : oddMask x <;> simp_all [ev]
    simp only [u,Bool.and_false,no,Bool.false_eq_true,if_false]
    exact ⟨le,fun j => fin j (fun k => False.elim (o k))⟩

structure Saturated (t : Bool) (T : List Gate) : Prop where
  covered : Covered t T
  pairs16 : (pairedHeavy t T).length = 16
  allHeavy : ∀ x ∈ wires T, oddMask x = false → 3 ≤ degreeAt T x →
    degreeAt T x = 3 ∧ x ∈ pairs (doubles t T)

theorem bothSaturated (s : Stable F T e a) (n : F.length = 76)
    (b : Rim.load false F = 96) (f : X F = 30) (g : X T = 30) :
    Saturated false F ∧ Saturated true T := by
  obtain ⟨U,V,p,q,u,v⟩ := Pieces.both s
  have l := massBalance (t:=false) q s.sameLength.symm v
  have k := massBalance (t:=true) p s.sameLength u
  obtain ⟨i,j⟩ := (paired76 s n).2.2 b
  obtain ⟨x,y⟩ := covered76 s n b
  obtain ⟨r,d⟩ := pairedRate false F
  obtain ⟨w,h⟩ := pairedRate true T
  have m := s.sameLength
  exact ⟨⟨y g,by omega,d (by omega)⟩,⟨x f,by omega,h (by omega)⟩⟩

#print axioms bothSaturated
end MC.Reverse.Label
