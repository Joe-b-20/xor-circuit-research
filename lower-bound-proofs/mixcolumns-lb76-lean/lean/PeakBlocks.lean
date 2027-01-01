import PeakGaps
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 3000000
variable {gs : List Gate} {x y h e : Mask} {g : Gate}

theorem apartBlocks (c : Region gs) (i : h ∈ shadow gs) (j : y ∈ shadow gs)
    (me : e ∈ absent true gs)
    (cross : ∀ x ∈ missLinks true gs h, ∀ z ∈ missLinks true gs y, ¬ (x = z ∨ Five.Link true gs x z))
    (a : ∀ x ∈ missLinks true gs h, ¬ (e = x ∨ Five.Link true gs e x))
    (b : ∀ x ∈ missLinks true gs y, ¬ (e = x ∨ Five.Link true gs e x)) : False := by
  let U := missLinks true gs h
  let W := missLinks true gs y
  let Q := absent true gs
  have pos : 0 < U.length := c.nonempty _ i
  have hj : h ≠ y := by
    intro k
    obtain ⟨x,m⟩ := List.exists_mem_of_length_pos pos
    subst y;exact cross x m x m (.inl rfl)
  have d : Q.Nodup := (evenND c.fr).filter _
  have du : U.Nodup := d.filter _
  have dw : W.Nodup := d.filter _
  have ne (x) (m : x ∈ U ++ W) : ¬ (e = x ∨ Five.Link true gs e x) :=
    (List.mem_append.mp m).elim (a x) (b x)
  have sub : U ++ W ⊆ Q := by
    intro x m
    rcases List.mem_append.mp m with k|k <;> exact (linkMem.mp k).1
  have dr : (U ++ W).Nodup := List.nodup_append.mpr ⟨du,dw,fun _ m _ n eq =>
    cross _ m _ n (.inl eq)⟩
  have m := Dense.remove (gs:=gs) (t:=true) d me dr sub
    (fun p => ne _ p (.inl rfl)) (fun x v r => ne _ v (.inr r))
  have off : U ++ W ⊆ Q.erase e := fun x v =>
    (List.mem_erase_of_ne (show x ≠ e from fun r => ne _ v (.inl r.symm))).mpr (sub v)
  have l := Dense.block (gs:=gs) (t:=true) (d.erase e) dw
    (fun _ k => off (List.mem_append.mpr (.inr k))) du
    (fun _ k => off (List.mem_append.mpr (.inl k))) (fun _ r s => cross _ r _ s (.inl rfl))
  have v := (Dense.minimumSum (U:=U) (k:=1) (f:=fun x => (misses true gs W x).length) (by
    intro x mx
    have eq : misses true gs W x = W := by
      apply List.filter_eq_self.mpr
      intro z mz
      have nn : ¬ Five.Link true gs x z := fun p => cross x mx z mz (.inr p)
      simp [nn]
    dsimp only; rw [eq];exact c.nonempty y j)).1
  have t : (holes true gs Q).length < 6 * min U.length W.length := c.tight _ i _ j hj
  rw [List.length_append] at m
  omega
end
#print axioms MC.Peak.apartBlocks
end MC.Peak
