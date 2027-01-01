import EchoPair
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

/-- A common offset can also be built at the cut. The cost of its
construction is included, even if it is not a wire of the given circuit. -/
def Robust (F : List Gate) :=
  ∀ A B, F = A ++ B → ∀ T (D : List Gate), containsAll (wires B) D →
    T ∈ D.map val ++ wires B → ∀ f : Flag, (∀ x ∈ T :: wires B, f x = false) →
    num (duplicate (T :: wires B) T f) A ≤ D.length +
      num (hard (T :: wires B) T f) A + (missing (shelf (T :: wires B) T f A)).length

theorem extendEdit {D : List Gate} (p : Computes (F++G)) (a : containsAll (wires G) D)
    (u : T ∈ D.map val ++ wires G) (e : ∀ x ∈ T :: wires G, f x = false) :
    ∃ H, Computes H ∧ H.length + num (duplicate (T :: wires G) T f) F ≤
      (F++G).length + D.length + num (hard (T :: wires G) T f) F +
        (missing (shelf (T :: wires G) T f F)).length := by
  let I := T :: wires G
  have m : I ⊆ D.map val ++ wires G := by
    intro x n
    rcases List.mem_cons.mp n with rfl|n
    · exact u
    exact List.mem_append_right _ n
  have s : wires G ⊆ I := fun _ n => List.mem_cons_of_mem _ n
  obtain ⟨v,w⟩ := joinValid.mp p.1
  have o : outputs ⊆ F.map val ++ I := by
    intro x z
    have y := p.2 x z
    rw [joinStock] at y
    exact List.mem_append.mpr ((List.mem_append.mp y).imp_right (fun n => s n))
  have t : T ∈ I := List.mem_cons_self
  obtain ⟨K,b,z,c⟩ := rewire t e (Bundle.monoRun w s)
  obtain ⟨L,h,y,k⟩ := fixEnd t e o
  have l := Supply.appendRun b (Bundle.monoRun h z)
  refine ⟨((L++K)++D)++G,⟨joinValid.mpr ⟨v,Supply.appendRun a (Bundle.monoRun l m)⟩,?_⟩,?_⟩
  · intro x r
    rw [joinStock,List.map_append,List.map_append,List.append_assoc,List.append_assoc]
    rcases List.mem_append.mp (y r) with n|n
    · exact List.mem_append_left _ n
    exact List.mem_append_right _ (List.mem_append.mpr ((List.mem_append.mp (z n)).imp_right
      (fun j => m j)))
  simp only [List.length_append];unfold I at *;omega

theorem robust (p : Minimum F) : Robust F := by
  rintro A B rfl T D a u f e
  obtain ⟨H,w,z⟩ := extendEdit p.1 a u e
  have := p.2 H w
  omega

end
end MC.Cut.Strip.Echo
