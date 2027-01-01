import EchoSaturated
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

/-- At any cut of a physical program, I is the stock before the suffix.
The translated suffix may choose new parents independently at each gate. -/
def shelf (I : Word) (T : Mask) (f : Flag) (F : List Gate) :=
  F.map (fun g => movedBy T f (val g)) ++ I

def pairAt (I : Word) (x : Mask) := ∃ g : Gate, g.1 ∈ I ∧ g.2 ∈ I ∧ val g = x

def duplicate (I : Word) (T : Mask) (f : Flag) (g : Gate) (F : List Gate) :=
  movedBy T f (val g) ∈ shelf I T f F
def hard (I : Word) (T : Mask) (f : Flag) (g : Gate) (F : List Gate) :=
  ¬ duplicate I T f g F ∧ ¬ pairAt (shelf I T f F) (movedBy T f (val g))

abbrev Check := Gate → List Gate → Prop
def num (p : Check) : List Gate → Nat
  | [] => 0
  | g::F => (if p g F then 1 else 0) + num p F

theorem monotone {p q : Check} (b : ∀ g F, p g F → q g F) (F : List Gate) :
    num p F ≤ num q F := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons g F ih =>
    rw [num,num]
    exact Nat.add_le_add (by by_cases m : p g F
                             · rw [if_pos m,if_pos (b _ _ m)];exact Nat.le_refl _
                             rw [if_neg m];exact Nat.zero_le _) ih

theorem constantNum (p : Gate → Bool) (F : List Gate) :
    num (fun g _ => p g) F = (F.filter p).length := by
  induction F with
  | nil => rfl
  | cons g F ih =>
    rw [num,ih,List.filter_cons]
    split <;> simp [Nat.add_comm]

theorem onShelf (e : ∀ x ∈ I, f x = false) (m : x ∈ F.map val ++ I) (T : Mask) :
    movedBy T f x ∈ shelf I T f F := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨g,v,rfl⟩ := List.mem_map.mp m
    exact List.mem_append_left _ (List.mem_map_of_mem v)
  rw [movedBy,if_neg (by simp [e _ m])]
  exact List.mem_append_right _ m

theorem emit (u : T ∈ I) (e : ∀ x ∈ I, f x = false) (w : containsAll I (g::F)) :
    ∃ K : List Gate, containsAll (shelf I T f F) K ∧
    movedBy T f (val g) ∈ K.map val ++ shelf I T f F ∧
    K.length + (if duplicate I T f g F then 1 else 0) ≤
       1 + (if hard I T f g F then 1 else 0) := by
  by_cases m : duplicate I T f g F
  · exact ⟨[],True.intro,m,by rw [if_pos m];simp⟩
  rw [if_neg m]
  by_cases y : pairAt (shelf I T f F) (movedBy T f (val g))
  · obtain ⟨k,a,b,z⟩ := y
    exact ⟨[k],⟨a,b,True.intro⟩,List.mem_cons.mpr (.inl z.symm),by simp⟩
  rw [if_pos (show hard I T f g F from ⟨m,y⟩)]
  have a := onShelf e w.1 T
  have b := onShelf e w.2.1 T
  let k : Gate := (movedBy T f g.1,movedBy T f g.2)
  have l := eval g T f
  dsimp only at l;split at l
  · exact ⟨[(val k,T),k],⟨List.mem_cons_self,List.mem_cons_of_mem _
      (show T ∈ shelf I T f F from List.mem_append_right _ u),a,b,True.intro⟩,List.mem_cons.mpr (.inl l.symm),by simp⟩
  exact (y ⟨k,a,b,l⟩).elim

theorem rewire (u : T ∈ I) (e : ∀ x ∈ I, f x = false) (w : containsAll I F) :
    ∃ K : List Gate, containsAll I K ∧ shelf I T f F ⊆ K.map val ++ I ∧
    K.length + num (duplicate I T f) F ≤ F.length + num (hard I T f) F := by
  induction F with
  | nil => exact ⟨[],True.intro,List.Subset.refl _,Nat.le_refl _⟩
  | cons g F ih =>
    obtain ⟨K,v,l,t⟩ := ih w.2.2
    obtain ⟨L,a,b,y⟩ := emit u e w
    refine ⟨L++K,Supply.appendRun v (Bundle.monoRun a l),?_,?_⟩
    · rw [List.map_append,List.append_assoc]
      intro x h
      rcases List.mem_cons.mp h with rfl|h
      · exact List.mem_append.mpr ((List.mem_append.mp b).imp_right (fun n => l n))
      exact List.mem_append_right _ (l h)
    rw [List.length_append,num,List.length_cons,num];omega

end
end MC.Cut.Strip.Echo
