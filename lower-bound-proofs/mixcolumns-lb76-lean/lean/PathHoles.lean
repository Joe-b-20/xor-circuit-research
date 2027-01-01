import TenInterior
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 2400000
variable {t : Bool} {gs : List Gate} {x y : Mask}

def index (t : Bool) (j : Nat) := if t then 5-j else (j+2)%8

theorem line (t : Bool) : ∀ i ∈ lanes t, ∀ j ∈ lanes t,
    (index t i = index t j → i = j) ∧
    (i = prevSite t j → index t i + 1 = index t j) := by
  cases t <;> decide +kernel

def Named (t : Bool) (gs : List Gate) (x : Mask) (i : Nat) :=
  ∃ A ∈ atlas t, A.2.1 = x ∧ Live t gs A ∧ index t A.1 = i

theorem route (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    ∃ f : Mask → Nat,
      (∀ x ∈ loaded t gs, ∀ y ∈ loaded t gs, f x = f y → x = y) ∧
      ∀ x ∈ loaded t gs, ∀ y ∈ loaded t gs, x ≠ y → Five.Link t gs x y →
        f x + 1 = f y ∨ f y + 1 = f x := by
  have haveName (x) (m : x ∈ loaded t gs) : ∃ i, Named t gs x i := by
    obtain ⟨i,a⟩ := List.mem_filter.mp m
    obtain ⟨A,b,rfl,c⟩ := atlasComplete wf fr i (of_decide_eq_true a)
    exact ⟨_,A,b,rfl,c,rfl⟩
  let f := fun x => if h : x ∈ loaded t gs then (haveName x h).choose else 0
  have k (x) (m : x ∈ loaded t gs) : Named t gs x (f x) := by
    rw [show f x = (haveName x m).choose from dif_pos m]
    exact (haveName x m).choose_spec
  refine ⟨f,?_,?_⟩
  · intro x m y n e
    obtain ⟨A,a,rfl,u,p⟩ := k _ m
    obtain ⟨B,b,rfl,v,q⟩ := k _ n
    have r := (line t _ (ground a u).1 _ (ground b v).1).1 (p.trans (e.trans q.symm))
    have s := u.2.1
    rw [r] at s
    exact identified wf fr u.1 s v.2.1
  intro x m y n ne h
  obtain ⟨A,a,rfl,u,p⟩ := k _ m
  obtain ⟨B,b,rfl,v,q⟩ := k _ n
  rw [← p,← q]
  have i := (ground a u).1
  have j := (ground b v).1
  have e := List.all_eq_true.mp (List.all_eq_true.mp (separateOK t) _ (indexOf a)) _ (indexOf b)
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at e
  rcases e with ((z|z)|z)|z
  · have s := u.2.1
    rw [z] at s
    exact False.elim (ne (identified wf fr u.1 s v.2.1))
  · exact .inl ((line t _ i _ j).2 z)
  · exact .inr ((line t _ j _ i).2 z)
  obtain ⟨r,_,⟨c,mc,g,_,pg⟩,d,md,l,_,pl⟩ := h
  have s := eqn_xor pg
  have w := eqn_xor pl
  have d : A.2.1 ^^^ B.2.1 ∈ pairs (core t) := by
    rw [show A.2.1 ^^^ B.2.1 = c ^^^ d by bv_decide]
    exact in_pairs mc md
  exact False.elim (Bool.eq_false_iff.mp z (Std.HashSet.contains_iff_mem.mpr
    (Std.HashSet.mem_ofList.mpr (List.contains_iff_mem.mpr d))))

theorem first (f : Mask → Nat) (Q : Word) (non : Q ≠ []) :
    ∃ x ∈ Q, ∀ y ∈ Q, f x ≤ f y := by
  induction Q with
  | nil => contradiction
  | cons x Q ih =>
    by_cases a : Q = []
    · subst Q;exact ⟨x,by simp,by simp⟩
    obtain ⟨y,m,k⟩ := ih a
    by_cases l : f x ≤ f y
    · exact ⟨x,List.mem_cons_self,fun z i => (List.mem_cons.mp i).elim
        (fun r => r ▸ Nat.le_refl _) (fun w => Nat.le_trans l (k _ w))⟩
    exact ⟨y,List.mem_cons_of_mem _ m,fun z i => (List.mem_cons.mp i).elim
      (fun r => by rw [r];omega) (k z)⟩

def lostPairs (a : Nat) := (a-1)*(a-2)

theorem forced (wf : wellFormed gs) (fr : Fresh gs) (Q : Word) (sub : Q ⊆ loaded t gs)
    (d : Q.Nodup) : lostPairs Q.length ≤ (holes t gs Q).length := by
  by_cases zero : Q = []
  · subst Q;exact Nat.zero_le _
  obtain ⟨f,one,step⟩ := route wf fr t
  obtain ⟨x,m,low⟩ := first f Q zero
  let R := Q.erase x
  have len : R.length = Q.length-1 := List.length_erase_of_mem m
  have n : x ∉ R := d.not_mem_erase
  have s : R ⊆ Q := fun _ i => List.mem_of_mem_erase i
  have dr : R.Nodup := d.erase _
  let p := fun y => decide (Five.Link t gs x y)
  have cap : (R.filter p).length ≤ 1 := by
    have a (y) (i : y ∈ R.filter p) : y ∈ loaded t gs ∧ f y = f x + 1 := by
      obtain ⟨j,k⟩ := List.mem_filter.mp i
      have e := step _ (sub m) _ (sub (s j)) (by rintro rfl;contradiction) (of_decide_eq_true k)
      have := low _ (s j)
      exact ⟨sub (s j),by omega⟩
    by_cases e : R.filter p = []
    · simp [e]
    obtain ⟨y,i⟩ := List.exists_mem_of_ne_nil _ e
    exact subLen (ys:=[y]) (dr.filter p) fun z j => List.mem_singleton.mpr
      (one z (a _ j).1 y (a _ i).1 ((a _ j).2.trans (a _ i).2.symm))
  have split := Five.splitLength R p
  have cut := Dense.remove (t:=t) (gs:=gs) d m (dr.filter fun y => !p y)
    (fun _ i => s (List.mem_filter.mp i).1)
    (fun i => n (List.mem_filter.mp i).1)
    (fun _ i => by have := (List.mem_filter.mp i).2;simpa [p] using this)
  have pos := List.length_pos_of_mem m
  have ih := forced wf fr R (List.Subset.trans s sub) dr
  have recu : lostPairs Q.length = lostPairs R.length + 2*(R.length-1) := by
    rw [len]
    match Q.length with
    | 0 | 1 | 2 => decide
    | j+3 => simp [lostPairs,Nat.mul_add,Nat.add_mul,Nat.mul_comm,Nat.add_comm]
  change 2*_ + (holes t gs R).length ≤ _ at cut
  omega
termination_by Q.length
decreasing_by rw [List.length_erase_of_mem m];omega

theorem pathBudget (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    ((usedPairs t gs (helpers t gs)).length : Int) + lostPairs (loaded t gs).length ≤
      pairCost (absent t gs).length := by
  have n : (absent t gs).Nodup := (evenND fr).filter _
  have s : loaded t gs ⊆ absent t gs := fun _ i => (List.mem_filter.mp i).1
  have d : (loaded t gs).Nodup := n.filter _
  have p : holes t gs (loaded t gs) ⊆ holes t gs (absent t gs) := by
    intro u i
    obtain ⟨a,b,c,z⟩ := (holeMem d).mp i
    exact (holeMem n).mpr ⟨s a,s b,c,z⟩
  have h := subLen ((orderND d d).filter _) p
  change (holes t gs (loaded t gs)).length ≤ (holes t gs (absent t gs)).length at h
  have k := forced wf fr (loaded t gs) (List.Subset.refl _) d
  have l := holeCount wf fr t
  unfold pairCost;omega
end
#print axioms MC.Lane.pathBudget
end MC.Lane
