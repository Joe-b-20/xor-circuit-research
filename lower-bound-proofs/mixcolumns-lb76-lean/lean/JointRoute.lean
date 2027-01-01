import JointEleven
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {F : List Gate} {tag : Gate → Mask} {g : Gate} {j : Nat}
def pool (F : List Gate) := box (stage F) 1 F

-- A marked gate with a path from an irrelevant position of interest.
def Crosses (F : List Gate) (tag : Gate → Mask) :=
  ∃ j ∈ positions, ∃ g ∈ F, onSite j (tag g) ∧
    ∃ x ∈ inputs, ((j = 0 ∧ x &&& stripe 1 ≠ 0) ∨
      (2 ≤ j ∧ low x ≠ 0 ∧ val g ∈ pool F)) ∧ Leads F x (val g)

theorem cancellation (p : Forward F (F.map tag)) (b : Crosses F tag) :
    ∃ j ∈ dirty F tag, j ≠ 1 ∧ ∃ g ∈ F, onSite j (tag g) ∧
      ∃ x ∈ inputs, ((j = 0 ∧ x &&& stripe 1 ≠ 0) ∨ (2 ≤ j ∧ low x ≠ 0 ∧ val g ∈ pool F)) ∧
        ∃ z ∈ missing (project j) false F tag, Leads F x z ∧ Leads F z (val g) := by
  obtain ⟨j,s,g,m,u,x,r,w,l⟩ := b
  have n : x ∉ seed (project j) false := by
    have a : ∀ i ∈ positions, (seed (project i) false).all fun y =>
        (i != 0 || y &&& stripe 1 == 0) && (decide (i < 2) || low y == 0) := by native_decide
    intro h
    have e := List.all_eq_true.mp (a _ s) x h
    simp only [Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at e
    rcases w with ⟨rfl,c⟩|⟨d,c,_⟩
    · exact c (e.1.resolve_left (by simp))
    exact c (e.2.resolve_left (by omega))
  have v := unpack u s
  have t := onPath p rfl r n l (by rw [gatePort _ p.fr tag m];exact v)
  obtain ⟨z,q,f⟩ := t
  have d : 0 < lossAt false F tag j := List.length_pos_of_mem q
  exact ⟨j,List.mem_filter.mpr ⟨s,decide_eq_true d⟩,by rcases w with ⟨a,_⟩|⟨a,_⟩ <;> omega,
    g,m,u,x,r,w,z,q,f⟩

theorem poolFacts (r : Fresh F) :
    inputs ⊆ pool F ∧ pool F ⊆ wires F ∧ Sealed (pool F) F := by
  obtain ⟨a,b,_,s,_⟩ := stageInfo r
  obtain ⟨l,_,q⟩ := boxInfo (stage F) 1 F
  refine ⟨a.trans l,?_,sealBox r s 1⟩
  intro x m
  rcases q x m with v|⟨h,y,rfl,_⟩
  · exact b v
  exact tailVal (List.mem_map_of_mem y)

theorem goalsIn (p : Forward F (F.map tag)) (n : ¬Crosses F tag) : goals ⊆ pool F := by
  obtain ⟨a,_,s⟩ := poolFacts p.fr
  have active : ∀ g ∈ F, onSite 0 (tag g) → val g ∈ pool F := by
    intro g m v
    have h : val g ∈ pool F ∧ val g &&& paidMask 1 = 0 := by
      apply ancestors (P:=fun x => x ∈ pool F ∧ x &&& paidMask 1 = 0)
        p.ok.1 _ _ (tailVal (List.mem_map_of_mem m))
      · intro x r u
        refine ⟨a r,?_⟩
        rw [(freeAt (j:=1) (.inl rfl)).2.1]
        exact Classical.byContradiction fun t => n ⟨0,by decide,g,m,v,x,r,.inl ⟨rfl,t⟩,u⟩
      intro k y b c
      have z : val k &&& paidMask 1 = 0 := by
        have e := b.2;have f := c.2;unfold val;bv_decide
      exact ⟨acceptAll y b.1 c.1 (by decide) z p.ok.1 p.fr,z⟩
    exact h.1
  let f := fun x => !(pool F).contains x
  have z : Zero f inputs := fun _ h => by simp [f,a h]
  have b := agreeForward p rfl (j:=0) (by decide) z (by
    intro g m u
    have y := active g m u
    obtain ⟨l,r⟩ := s g m y
    simp [parity,eqn,f,y,l,r])
  intro x m
  simpa [f] using b x m

theorem uniqueSite (p : Forward F (F.map tag)) (n : ¬Crosses F tag)
    (m : g ∈ F) (u : region (pool F) g) (v : j ∈ sites F tag g) : j = 0 := by
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp u
  obtain ⟨s,r⟩ := List.mem_filter.mp v
  obtain ⟨q,d⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp r).1
  by_cases l : j = 1
  · subst j;unfold pool at b;rw [b] at q;contradiction
  apply Classical.byContradiction
  intro e
  have h : low (val g) = 0 := by
    apply ancestors (P:=fun y => low y = 0) p.ok.1 _ _ (tailVal (List.mem_map_of_mem m))
    · intro x t a
      exact Classical.byContradiction fun k => n ⟨j,s,g,m,d,x,t,
        .inr ⟨by omega,k,List.contains_iff_mem.mp b⟩,a⟩
    intro k _ a h
    unfold low val at *;bv_decide
  exact bne_iff_ne.mp c h

theorem mustPay (p : Forward F (F.map tag)) (s : surplus F tag 1 = 0) :
    spans (diagIn (pool F)) := by
  obtain ⟨a,_,r⟩ := poolFacts p.fr
  obtain ⟨Q,w,o,v⟩ := usableForward p rfl a r (j:=1) (by decide)
  have k : portion (pool F) tag F 1 ≤ volume F tag 1 + saving (pool F) F tag 1 :=
    partitionEach (pay (pool F) tag 1) (saved (pool F) F tag 1) F
  apply forceBasis (Back.purePlus p.fr) _ w o
  · rw [Back.bookUnit]
    have y : feeAt (stage F) 1 = L Kind.first (book 1 (stage F)) := by
      rw [feeAt,if_pos (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero]
    rw [surplus,y,show billAt 1 = 14 by decide] at s
    omega
  have y := (boxInfo (stage F) 1 F).2.1
  rw [if_pos (by decide)] at y
  intro x m
  rcases List.mem_cons.mp m with rfl|t
  · exact .inl List.mem_cons_self
  exact (y _ t).imp_left fun b => List.mem_cons_of_mem _ b
end MC.Cut.Strip.Joint
