import ColorSpan
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 2700000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h e b : Mask} {L K H : Word}

def paidGates (t : Bool) (gs : List Gate) :=
  gs.filter fun g => decide (1 ≤ tax t g)
theorem paidCost (t : Bool) (gs : List Gate) :
    ((paidGates t gs).length : Int) ≤ Y gs + HH t gs := by
  induction gs with
  | nil => simp [paidGates,Y,HH,hh]
  | cons g gs ih =>
    have := taxNonneg t g
    simp only [paidGates,List.filter_cons,decide_eq_true_eq,Y,HH,hh,List.map_cons,
      List.sum_cons,Int.natCast_add,tax] at ih this ⊢
    split <;> (try rw [List.length_cons]) <;> omega

theorem grow (C : Mask → Mask) (a : ∀ b ∈ core t, C b = ink t b)
    (wf : wellFormed gs) (cost : ∀ g ∈ gs, xx ((eqn g).map C) ∈ sums L) :
    ∀ x ∈ wires gs, C x ∈ sums L := by
  induction gs with
  | nil =>
    intro x m
    rw [a _ (List.mem_append.mpr (.inl m)),ink,(facts t).1 _ m,
      show project t 0 = 0 by cases t <;> rfl]
    exact zero _
  | cons g gs ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    specialize ih w (fun x i => cost _ (List.mem_cons_of_mem _ i))
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · have k := cost _ List.mem_cons_self
      simp only [eqn,List.map_cons,List.map_nil,xx,List.foldr_cons,List.foldr_nil,
        BitVec.xor_zero] at k
      have v := add (ih _ r) (add (ih _ l) k)
      simpa only [← BitVec.xor_assoc (C g.1) (C g.1),BitVec.xor_self,BitVec.zero_xor,
        ← BitVec.xor_assoc (C g.2) (C g.2)] using v
    exact ih _ m

def targets (t : Bool) := (chosen t).map (ink t)
theorem fund (ok : Run t gs) (sub : sums (bills t gs) ⊆ sums L)
    (all : ∀ h ∈ helpers t gs, rCount t gs h = 0 → Covers t gs L h) :
    ∃ K : Word, (K.length : Int) ≤ Y gs + HH t gs ∧ sums (targets t) ⊆ sums (K ++ L) := by
  obtain ⟨C,a,p⟩ := coloring ok.1 sub all
  let K := (paidGates t gs).map fun g => xx ((eqn g).map C)
  refine ⟨K,by simpa only [K,List.length_map] using paidCost t gs,?_⟩
  have c : ∀ g ∈ gs, xx ((eqn g).map C) ∈ sums (K ++ L) := by
    intro g m
    by_cases u : 1 ≤ tax t g
    · exact memberSum (List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨g,List.mem_filter.mpr ⟨m,decide_eq_true u⟩,rfl⟩)))
    exact appR K L (p g m (by omega))
  apply included
  intro x i
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp i
  have b := ((facts t).2.1 y (List.mem_filter.mp j).1).1
  rw [← a y b]
  exact grow C a ok.1 c y (ok.2 b)

theorem size (ok : Run t gs) (sub : sums (bills t gs) ⊆ sums L)
    (all : ∀ h ∈ helpers t gs, rCount t gs h = 0 → Covers t gs L h) :
    (needBits t : Int) ≤ Y gs + HH t gs + L.length := by
  obtain ⟨K,a,b⟩ := fund ok sub all
  have i : (targets t).length = needBits t ∧ (sums (targets t)).Nodup := independentColors t
  have l := subLen i.2 b
  rw [sumsize,sumsize,i.1] at l
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp l
  rw [List.length_append] at this
  omega

theorem others (d : H.Nodup) (floor : ∀ x ∈ H, 3 ≤ degree t gs x) :
    ∃ L : Word, sums (bills t gs) ⊆ sums L ∧
      (L.length : Int) = (bills t gs).length + total t gs H dark ∧
      ∀ x ∈ H, rCount t gs x = 0 → Covers t gs L x := by
  induction H with
  | nil => exact ⟨bills t gs,List.Subset.refl _,by simp [total],by simp⟩
  | cons x H ih =>
    obtain ⟨L,sub,len,c⟩ := ih (List.nodup_cons.mp d).2
      (fun y i => floor y (List.mem_cons_of_mem _ i))
    rw [total_cons]
    by_cases z : rCount t gs x = 0
    · let V := (missLinks t gs x).map (request t gs x)
      let K := V.tail.map (V.headD 0 ^^^ ·)
      have a : 3 ≤ uCount t gs x := by
        have := floor x List.mem_cons_self;unfold degree at this;omega
      refine ⟨L ++ K,fun _ i => appL L K (sub i),?_,?_⟩
      · have v : K.length = uCount t gs x - 1 := by simp [K,V,uCount]
        rw [List.length_append,v,dark,if_pos z];omega
      intro y j n
      rcases List.mem_cons.mp j with rfl|m
      · refine ⟨V.headD 0,?_⟩
        intro e i
        rw [BitVec.xor_comm]
        rcases firstDiff (Q:=V) (List.mem_map_of_mem (f:=request t gs y) i) with q|q
        · rw [q];exact zero _
        exact appR L K (memberSum q)
      exact (c y m n).more (appL L K)
    refine ⟨L,sub,by simp [dark,z,len],?_⟩
    intro y j n
    rcases List.mem_cons.mp j with rfl|m
    · contradiction
    exact c y m n

theorem permInt {A B : List Int} (p : A.Perm B) : A.sum = B.sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Int.add_left_comm]
  | trans _ _ i j => exact i.trans j

theorem exceptOne (fr : Fresh gs) (m : h ∈ helpers t gs)
    (s : Strict t gs) (z : rCount t gs h = 0) :
    ∃ L : Word, sums (bills t gs) ⊆ sums L ∧
      (L.length : Int) + uCount t gs h = (bills t gs).length + stat t gs dark + 1 ∧
      ∀ x ∈ helpers t gs, x ≠ h → Covers t gs L x := by
  let H := helpers t gs
  have d : H.Nodup := (ndOdd fr).filter _
  obtain ⟨L,k,n,c⟩ := others (t:=t) (gs:=gs) ((d.erase h))
    (fun x i => (s.1 _ (List.mem_of_mem_erase i)).1)
  refine ⟨L,k,?_,?_⟩
  · have p := List.perm_cons_erase m
    have w : stat t gs dark = total t gs (h::H.erase h) dark :=
      permInt (p.map (fun x => dark (rCount t gs x) (uCount t gs x)))
    rw [w,total_cons,dark,if_pos z];omega
  intro x i ne
  by_cases r : rCount t gs x = 0
  · exact c x ((List.mem_erase_of_ne ne).mpr i) r
  exact anchored (List.mem_filter.mpr ⟨i,decide_eq_true (Nat.pos_of_ne_zero r)⟩) k
end
end MC.Dense
