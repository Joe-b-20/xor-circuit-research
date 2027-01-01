import PortalsParity
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}

variable {c : Point}
theorem precursor {b : Spot} (q : Good F c) (e : Early F c b) (l : ¬Lens.entry F c.t b.1 b.2) :
    ∃ a, Early F c a ∧ Sends F c.t a b := by
  obtain ⟨m,u,d,v⟩ := e.2.2
  obtain ⟨p,r⟩ := q.ok.closed _ m _ (List.mem_filter.mp u).1 (used u)
  have y : ∃ x, (x = b.2.1 ∨ x = b.2.2) ∧ x.getLsbD c.t := by
    unfold val at v
    rw [BitVec.getLsbD_xor] at v
    by_cases a : b.2.1.getLsbD c.t
    · exact ⟨_,.inl rfl,a⟩
    exact ⟨b.2.2,.inr rfl,by simpa [a] using v⟩
  obtain ⟨x,z,k⟩ := y
  have n : x ∉ stage F := by
    intro w
    apply l
    refine ⟨m,u,d,?_⟩
    rcases z with rfl|rfl
    · exact .inl ⟨w,k⟩
    exact .inr ⟨w,k⟩
  have a : usedAt F b.1 x := by rcases z with rfl|rfl;exact p;exact r
  have c1 : x ∈ wires (front F c b.1) := by
    apply allWires (q.wf _) e.1
    rcases z with rfl|rfl <;> simp [eqn]
  obtain ⟨h,w,rfl,f⟩ := source q.ok (List.mem_filter.mp u).1 a c1 n
  have j : h ∈ front F c (place F (val h) b.1) := by
    by_cases t : place F (val h) b.1 = b.1
    · rw [t];exact w
    have z : place F (val h) b.1 < c.i := by
      have := leftOf e.1;have := placeLe F (val h) b.1;omega
    rw [Trail.front,if_pos z];exact (q.dom _).2.1 w
  exact ⟨(_,h),⟨j,(blockPlace _ _ _).trans e.2.1,(q.dom _).2.1 w,f,moved d,k⟩,m,u,d,z,rfl⟩

def march (F : List Gate) (c : Point) :=
  (slots F).filter fun a => decide (Early F c a ∧ ¬ Lens.entry F c.t a.1 a.2)
def sources (F : List Gate) (c : Point) :=
  (slots F).filter fun a => decide (Early F c a ∧ Lens.entry F c.t a.1 a.2)

theorem dualSplit (F : List Gate) (c : Point) :
    (march F c).length + (sources F c).length =
    ((slots F).filter fun a => decide (Early F c a)).length := by
  unfold march sources
  generalize slots F = L
  induction L with
  | nil => simp
  | cons x L ih =>
    by_cases h : Early F c x <;> by_cases e : Lens.entry F c.t x.1 x.2 <;>
      simp [h,e] at ih ⊢ <;> omega

theorem endCount (q : Good F c) : (ends F c).length ≤ (sources F c).length := by
  let R := march F c
  have existsPrev : ∀ b, ∃ a : Spot, b ∈ R → Early F c a ∧ Sends F c.t a b := by
    intro b
    by_cases h : b ∈ R
    · obtain ⟨e,l⟩ := of_decide_eq_true (List.mem_filter.mp h).2
      obtain ⟨a,v⟩ := precursor q e l
      exact ⟨a,fun _ => v⟩
    exact ⟨b,fun m => (h m).elim⟩
  let f := fun b => Classical.choose (existsPrev b)
  have fprop (b) (m : b ∈ R) : Early F c (f b) ∧ Sends F c.t (f b) b :=
    Classical.choose_spec (existsPrev b) m
  have inR (b) (m : b ∈ R) := (of_decide_eq_true (List.mem_filter.mp m).2).1.1
  have nd : (R.map f ++ ends F c).Nodup := by
    refine List.nodup_append.mpr ⟨injMapND ((slotsDistinct q.ok).filter _) ?_,
      (slotsDistinct q.ok).filter _,?_⟩
    · intro b m d n e
      have y := fprop d n;rw [←e] at y
      exact q.unique y.1 (inR b m) (fprop b m).2 y.2
    intro u a v h r
    subst v
    obtain ⟨b,m,rfl⟩ := List.mem_map.mp a
    exact (of_decide_eq_true (List.mem_filter.mp h).2).2 ⟨b,inR b m,(fprop b m).2⟩
  have t := subLen nd (ys:=(slots F).filter fun a => decide (Early F c a)) (by
    intro x m
    rcases List.mem_append.mp m with m|m
    · obtain ⟨b,r,rfl⟩ := List.mem_map.mp m
      have e := (fprop b r).1
      exact List.mem_filter.mpr ⟨slot e.2.2.1 e.2.2.2.1,decide_eq_true e⟩
    obtain ⟨l,h⟩ := List.mem_filter.mp m
    exact List.mem_filter.mpr ⟨l,decide_eq_true (of_decide_eq_true h).1⟩)
  rw [List.length_append,List.length_map,←dualSplit] at t
  exact Nat.le_of_add_le_add_left t

theorem endBound (q : Good F c) :
    (ends F c).length ≤ (entries F (block c.i) c.t).length := by
  apply Nat.le_trans (endCount q)
  apply subLen ((slotsDistinct q.ok).filter _)
  intro a m
  obtain ⟨e,v⟩ := of_decide_eq_true (List.mem_filter.mp m).2
  exact entryMem.mpr ⟨e.2.1,v⟩

end
end MC.Cut.Strip.Portals
