import EchoProgram
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

theorem passStock (P : Bundle.Plan) (d : dropHigh i)
    (m : x ∈ Bundle.stock P (i-1)) (z : x &&& stripe i = 0) :
    x ∈ Bundle.supply P i := by
  by_cases v : x = 0
  · rw [v];exact List.mem_cons_self
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  rw [Bundle.carry,if_pos d]
  rw [Bundle.stock,Bundle.plain _ (prevPlain d).1] at m
  exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp m).imp_right
    (fun u => (List.mem_cons.mp u).resolve_left v)),beq_iff_eq.mpr z⟩

theorem Setup.next (a : Setup P j T b f) (s : i ∈ positions) (d : dropHigh i)
    (e : i-1=j) : Solved P j i T b f := by
  subst j
  have m : Bundle.supply P (i-1) ⊆ Bundle.supply (solution P (i-1) T b f) i := by
    rw [Bundle.plain P (prevPlain d).1]
    intro y u
    rcases List.mem_cons.mp u with rfl|u
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ (List.mem_append_left _ u)
  apply inside a s (.inr ⟨d,rfl⟩) m
  intro x u
  by_cases y : x ∈ Bundle.supply P (i-1)
  · simpa [movedBy,a.init x y] using m y
  have w : x ≠ 0 ∧ x ∉ stage P.root := by
    rw [Bundle.plain _ (prevPlain d).1] at y
    simpa using y
  have n := ((List.mem_append.mp ((List.mem_cons.mp u).resolve_left w.1)).resolve_left w.2)
  rw [Bundle.carry,if_pos d] at n
  obtain ⟨k,h⟩ := List.mem_filter.mp n
  have z := beq_iff_eq.mp h
  apply passStock _ d (a.start.2.2 _ (List.mem_append_left _ ((List.mem_append.mp k).resolve_right w.2)))
  have v : Lens.window (i-1) &&& stripe i = 0 := by
    have l : i=1 ∨ i=4 := by simpa [dropHigh] using d
    rcases l with rfl|rfl <;> decide
  have t := a.inView
  unfold seeAt at t
  rw [movedBy];split <;> bv_decide

theorem Setup.valid (a : Setup P j T b f) : Bundle.Valid (solution P j T b f) := by
  have pair (i : Nat) (s : i ∈ positions) :
      let Q := solution P j T b f
      containsAll (Bundle.supply Q i) (Q.run i) ∧ primary (col i) ⊆ Bundle.stock Q i := by
    dsimp only
    by_cases d : region j i
    · have v : Solved P j i T b f := by
        rcases d with rfl|⟨h,e⟩
        · exact a.start
        exact a.next s h e
      exact ⟨v.1,v.2.1⟩
    rw [Bundle.stock,rootSupply _ _ _ _ _ _ (.inr d),
      show (solution P j T b f).run i = P.run i from if_neg d]
    exact ⟨a.ok.ready _ s,a.ok.out _ s⟩
  exact ⟨a.ok.wf,a.ok.fr,fun _ s => (pair _ s).1,fun _ s => (pair _ s).2⟩

end
end MC.Cut.Strip.Echo
