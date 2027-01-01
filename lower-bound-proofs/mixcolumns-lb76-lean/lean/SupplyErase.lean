import SupplyOne
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 7000000
set_option maxRecDepth 13000
variable {G F : List Gate} {I J : Word} {x y z : Mask}

-- Project along one odd position-2 input. Every even component stays fixed.
def erase (z x : Mask) := x ^^^ if even (nib 2 x) then 0 else z

theorem eraseAdd (z x y : Mask) : erase z (x ^^^ y) = erase z x ^^^ erase z y := by
  simp only [erase,nibXor,even];bv_decide

def survives (z : Mask) (g : Gate) := erase z g.1 != 0 && erase z g.2 != 0

theorem eraseRun (w : containsAll I G) (z : Mask) :
    ∃ H : List Gate, containsAll (I.map (erase z)) H ∧ H.length = (G.filter (survives z)).length ∧
      ∀ x ∈ G.map val ++ I, erase z x ∈ H.map val ++ I.map (erase z) := by
  induction G with
  | nil => exact ⟨[],True.intro,rfl,fun _ m => List.mem_map_of_mem m⟩
  | cons g G ih =>
    obtain ⟨H,c,n,q⟩ := ih w.2.2
    have a := q _ w.1
    have b := q _ w.2.1
    have e : erase z (val g) = erase z g.1 ^^^ erase z g.2 := eraseAdd _ _ _
    rw [List.filter_cons];split
    · refine ⟨(erase z g.1,erase z g.2)::H,⟨a,b,c⟩,by simp [n],?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|l
      · rw [e];exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (q _ l)
    next h =>
      refine ⟨H,c,n,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|l
      · rw [e]
        by_cases t : erase z g.1 = 0
        · simpa [t] using b
        have l : erase z g.2 = 0 := Classical.byContradiction fun d =>
          h (Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr t,bne_iff_ne.mpr d⟩)
        simpa [l] using a
      exact q _ l

theorem eraseSource (p : basic I) (hi : small I 7) (e : localTo 2 z) :
    basic (I.map (erase z)) ∧ small (I.map (erase z)) 7 := by
  have fact (x) (m : x ∈ I) :
      erase z x = x ∨ localTo 2 (erase z x) ∧ localTo 2 x := by
    have a := p.1 x m 2 (by decide)
    simp only [erase,localTo,stripe,nib,even] at a e ⊢;bv_decide
  constructor
  · constructor
    · intro y h
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
      rcases fact _ m with d|d
      · rw [d];exact p.1 _ m
      suffices ∀ u, localTo 2 u → Pure u from this _ d.1
      intro u l i a b
      have c : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
        simpa [positions,List.range_succ] using a
      rcases c with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp only [localTo,stripe,nib] at l b ⊢ <;> bv_decide
    intro i a x m b
    obtain ⟨t,r,rfl⟩ := List.mem_map.mp m
    rcases fact _ r with d|d
    · rw [d] at b ⊢;exact p.2 i a t r b
    have k : ∀ u, localTo 2 u → ∀ i ∈ [3,11,19,27], u.getLsbD i → False := by
      intro u l i h v
      simp only [List.mem_cons,List.not_mem_nil,or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;> unfold localTo stripe at l <;> bv_decide
    exact (k _ d.1 i a b).elim
  apply limited hi
  intro x m
  obtain ⟨t,r,rfl⟩ := List.mem_map.mp m
  have f : nib 7 (erase z t) = nib 7 t := by
    unfold localTo stripe at e
    simp only [erase,nib];bv_decide
  rw [f];exact booked 7 r

theorem noOdd (w : containsAll I G) (r : ready I G) (p : basic I)
    (hi : small I 7) (n : G.length ≤ 16) (m : z ∈ I) (odd : ¬even (nib 2 z)) :
    ∀ g ∈ G, z = g.1 ∨ z = g.2 → False := by
  have l := p.1 _ m 2 (by decide) (by intro u;rw [u] at odd;exact odd (by decide))
  obtain ⟨c,h⟩ := eraseSource p hi l
  obtain ⟨H,a,b,t⟩ := eraseRun w z
  have keep (x) (k : x ∈ G.map val ++ I) (e : even (nib 2 x)) :
      x ∈ H.map val ++ I.map (erase z) := by
    have i := t _ k
    rw [erase,if_pos e,show x ^^^ (0:Mask) = x by bv_decide] at i;exact i
  obtain ⟨s,x,k,y,j,v,o,q⟩ := r
  have u : ready (I.map (erase z)) H :=
    ⟨fun _ d => keep _ (s d) (Bool.and_eq_true_iff.mp (List.all_eq_true.mp needed.1 _ d)).2,
     x,keep _ k (by rw [q.2.1.2];decide),y,keep _ j (by rw [q.2.2.1.2];decide),
     v,keep _ o (by rw [q.2.2.2.2];decide),q⟩
  have d := oneSide a u c h
  have all : G.filter (survives z) = G :=
    List.Sublist.eq_of_length List.filter_sublist (Nat.le_antisymm (List.length_filter_le _ _) (by omega))
  intro g mg e
  have t := Bool.and_eq_true_iff.mp (List.mem_filter.mp (show g ∈ G.filter (survives z) by rw [all];exact mg)).2
  have zero : erase z z = 0 := by rw [erase,if_neg odd];bv_decide
  rcases e with e|e
  · exact bne_iff_ne.mp t.1 (e ▸ zero)
  exact bne_iff_ne.mp t.2 (e ▸ zero)
end MC.Cut.Strip.Supply
