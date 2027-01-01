import Relations

namespace MC.FourTerm
open MC.Short MC.Sharing
set_option maxHeartbeats 2000000

variable {x y a b c : Mask} {f : Test} {H Y : Word}

theorem transferred (p : Pass f (singles x)) (r : Rule (H ++ B) f)
    (hy : y ∈ H) (ha : a ∈ B) (hb : b ∈ B) (h : x ^^^ a ∈ pairs B) :
    One x y a b f := by
  obtain ⟨i,hi,k⟩ := List.mem_flatMap.mp h
  obtain ⟨j,hj,e⟩ := List.mem_map.mp k
  apply One.rot
  intro eq
  have s := single p ha hi hj e.symm
  exact s.trans (r _ (List.mem_append.mpr (.inr hi)) _ (List.mem_append.mpr (.inr hj))
    _ (List.mem_append.mpr (.inl hy)) _ (List.mem_append.mpr (.inr hb)) (e.trans eq))

theorem redundant (p : Pass f (singles x)) (r : Rule (H ++ B) f)
    (hy : y ∈ H) (ha : a ∈ B) (hb : b ∈ B) (fx : full x) (fy : full y) :
    One x y a b f := by
  by_cases ne : x = y
  · subst y;exact repeated _ _ _ _
  intro h
  rcases collide fx fy ne ha hb h with k|k
  · exact transferred p r hy ha hb k h
  · exact (transferred p r hy hb ha k).flip h

/-- Every old helper is charged once, except for at most one full helper
when the new point itself has three boundary representations. -/
def Omit (x : Mask) (H Y : Word) : Prop :=
  ∀ y ∈ H, y ∉ Y → full x = true ∧ full y = true ∧
     ∀ z ∈ H, z ∉ Y → z = y

theorem handle (omitOne : Omit x H Y) (p : Pass f (singles x)) (r : Rule (H ++ B) f)
    (test : Covers x (H ++ B) Y f) (hy : y ∈ H) (ha : a ∈ H ++ B) (hb : b ∈ H ++ B) :
    One x y a b f := by
  have sy : y ∈ H ++ B := List.mem_append.mpr (.inl hy)
  by_cases u : y ∈ Y
  · exact test _ u _ ha _ hb
  by_cases v : a ∈ Y
  · exact (test _ v _ sy _ hb).rot
  by_cases w : b ∈ Y
  · exact (test _ w _ sy _ ha).rot.flip
  obtain ⟨fx,fy,same⟩ := omitOne y hy u
  rcases List.mem_append.mp ha with k | k
  · have := same _ k v
    subst a
    exact (repeated f _ _ _).sym.rot.flip
  rcases List.mem_append.mp hb with l | l
  · have := same _ l w
    subst b
    exact (repeated f _ _ _).sym.rot
  exact redundant p r hy k l fx fy

theorem addPoint (omitOne : Omit x H Y) (p : Pass f (singles x)) (r : Rule (H ++ B) f)
    (test : Covers x (H ++ B) Y f) : Rule ((x::H) ++ B) f := by
  apply extend r
  intro a ha b hb c hc
  rcases List.mem_append.mp ha with i|i
  · exact handle omitOne p r test i hb hc
  rcases List.mem_append.mp hb with j|j
  · exact (handle omitOne p r test j ha hc).rot
  rcases List.mem_append.mp hc with k|k
  · exact (handle omitOne p r test k ha hb).rot.flip
  exact single p i j k

def bonus (H : Word) : Nat := if H.any full then 1 else 0

def cap : Nat → Nat
  | 0 => 0
  | n+1 => cap n + 2 + n

theorem plan (x : Mask) (H : Word) :
    ∃ Y, Omit x H Y ∧ (singles x).length + Y.length + bonus H ≤
      2 + H.length + bonus (x::H) := by
  have bound : (bucket x).length ≤ 3 := multiplicity false x
  have n : (singles x).length = (bucket x).length := List.length_map _
  have all : Omit x H H := fun _ m a => (a m).elim
  cases e : full x with
  | false =>
    have k : (bucket x).length ≠ 3 := fun q => by simp [full,q] at e
    refine ⟨H,all,?_⟩
    rw [show bonus (x::H) = bonus H by simp [bonus,e]]
    omega
  | true =>
    cases m : H.any full with
    | false =>
      refine ⟨H,all,?_⟩
      simp [bonus,e,m];omega
    | true =>
      obtain ⟨y,hy,fy⟩ := List.any_eq_true.mp m
      have missing (z : Mask) (hz : z ∈ H) (a : z ∉ H.erase y) : z = y := by
        by_cases d : z = y
        · exact d
        exact (a ((List.mem_erase_of_ne d).mpr hz)).elim
      refine ⟨H.erase y,?_,?_⟩
      · intro z hz a
        have := missing z hz a
        subst z
        exact ⟨e,fy,missing⟩
      · have pos := List.length_pos_of_mem hy
        simp [bonus,e,m,List.length_erase_of_mem hy];omega

theorem budget (H : Word) : ∃ D : List Word, D.length ≤ cap H.length + bonus H ∧
    ∀ f, Pass f D → Rule (H ++ B) f := by
  induction H with
  | nil => exact ⟨[],Nat.le_refl _,fun f _ => baseRule f⟩
  | cons x H ih =>
    obtain ⟨D,nd,old⟩ := ih
    obtain ⟨Y,sk,ns⟩ := plan x H
    obtain ⟨E,ne,pairsOK⟩ := choosePairs x (H ++ B) Y
    refine ⟨(singles x ++ E) ++ D,?_,?_⟩
    · rw [List.length_append,List.length_append,List.length_cons,cap];omega
    intro f ok
    have r := old f (fun _ m => ok _ (List.mem_append.mpr (.inr m)))
    have s : Pass f (singles x ++ E) := fun _ m => ok _ (List.mem_append.mpr (.inl m))
    exact addPoint sk (fun _ m => s _ (List.mem_append.mpr (.inl m))) r
      (pairsOK f r (fun _ m => s _ (List.mem_append.mpr (.inr m))))

#print axioms MC.FourTerm.budget
end MC.FourTerm
