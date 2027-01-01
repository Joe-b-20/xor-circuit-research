import SpanResult
namespace MC.Cut.Strip.Fold.Triad.Beyond
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
variable {j1 j2 : Nat} {o : Spot}

/-- The possible nonempty arrival lists at a block with a saving of at most
three. Double entries are single nonstage values by `doubleNotStage`. -/
def Shape (F : List Gate) (s : Nat) :=
  Bridge.DoubleEntry F s ∨ (∃ w Y, Bridge.Uniform F s w Y) ∨ Bridge.Triangle F s

theorem doubleNotStage (q : Bridge.DoubleEntry F s) :
    ∃ a, arrivals F s = [a] ∧ signal F a ∉ stage F := by
  obtain ⟨a,e,_,v,_⟩ := q
  have m : a ∈ arrivals F s := by simp [e]
  exact ⟨a,e,by rw [v];exact nonstage (arrival.mp m).2.1⟩

/- The local arguments of Relay93 and RelayShape only use the saving
bound on this block. In particular they do not require a straight partner. -/
theorem thinBound (p : Valid F) (cap : ∀ n, CanSave F s n → n ≤ 3) :
    Portals.due F s ≤ 3 ∧ (arrivals F s).length ≤ 3 ∧
      (2 ≤ (arrivals F s).length → ¬Isolates F s) := by
  have a := cap _ (Portals.stronger p s)
  refine ⟨a,by unfold Portals.due bandCost at a;split at a <;> omega,?_⟩
  intro n u
  have := cap _ (oldCredit p (Ripple.twoExtra u));omega

theorem oneForked (p : Valid F) (e : arrivals F s = [a]) : Forked F s := by
  have m : a ∈ arrivals F s := by simp [e]
  obtain ⟨t,v⟩ := bitOf (arrival.mp m).2.2.2
  have k : entries F s t ⊆ [a] := by rw [←e];exact fun _ u => (fromEntry p u).1
  have n : (entries F s t).length ≤ [a].length := subLen (((slotsDistinct p).filter _).filter _) k
  have y := List.length_pos_of_mem (intoEntry p m v)
  rw [List.length_cons,List.length_nil] at n
  obtain ⟨c,_,u,_,l⟩ := oneFork p (r:=s) (t:=t) (by omega)
  exact ⟨c.t,tip c,l,u⟩

theorem threeThin (p : Valid F) (cap : ∀ n, CanSave F s n → n ≤ 3)
    (e : arrivals F s = [a,d,o]) :
    ThreeWay F s := by
  obtain ⟨y,_,u⟩ := thinBound p cap
  have n : (arrivals F s).length = 3 := by simp [e]
  have st (a) (m : a ∈ arrivals F s) := fullStage p (by omega : Portals.due F s ≤ (arrivals F s).length) m
  have nz (a) (m : a ∈ arrivals F s) : signal F a ≠ 0 := (arrival.mp m).2.2.2
  have h := nz a (by simp [e]);have k := nz d (by simp [e]);have l := nz o (by simp [e])
  obtain ⟨t,v,b⟩ := laneStage p (st _ (by simp [e])) h
  refine ⟨n,st,?_⟩
  rcases tripleLaw p (u (by omega)) e with ⟨j,g⟩|j
  · have m : ∀ i ∈ arrivals F s, signal F i = signal F a := by simp [e,←j,←g]
    exact ⟨⟨t,v,fun _ a => by rw [m _ a];exact b⟩,.inl ⟨tripleFork p n m h,_,m⟩⟩
  obtain ⟨w,z,y⟩ := laneStage p (st _ (by simp [e])) k
  obtain ⟨i,m,x⟩ := laneStage p (st _ (by simp [e])) l
  obtain rfl := sameLane v b h z y k m x j
  have c : localTo t (signal F o) := by unfold localTo at b y ⊢;bv_decide
  refine ⟨⟨t,v,?_⟩,.inr ⟨?_,a,d,o,e,j⟩⟩
  · intro g h;simp [e] at h;rcases h with rfl|rfl|rfl <;> assumption
  intro fork
  obtain ⟨i,w⟩ := allCarry p cap fork
  have z1 := congrArg (fun x : Mask => x.getLsbD i) j
  simp [w a (by simp [e]),w d (by simp [e]),w o (by simp [e])] at z1

theorem shape (p : Valid F) (m : s ∈ affected F) (cap : ∀ n, CanSave F s n → n ≤ 3) :
    Shape F s := by
  obtain ⟨_,n,y⟩ := thinBound p cap
  match g : arrivals F s with
  | [] =>
    obtain ⟨i,j,h,k,_,a⟩ := originIn p (r:=s) (of_decide_eq_true (List.mem_filter.mp m).2)
    have w := (fromEntry p (r:=s) (a:=(j,h)) (t:=i) (entryMem.mpr ⟨a,k⟩)).1
    rw [g] at w;contradiction
  | [a] =>
    have ma : a ∈ arrivals F s := by simp [g]
    by_cases st : signal F a ∈ stage F
    · have ne : signal F a ≠ 0 := (arrival.mp ma).2.2.2
      obtain ⟨w,h,u⟩ := laneStage p st ne
      exact .inr (.inl ⟨w,_,h,u,st,ne,by simp [g]⟩)
    exact .inl ⟨a,g,oneForked p g,importedValue p ma st⟩
  | [a,d] =>
    have ma : a ∈ arrivals F s := by simp [g]
    have neq : a ≠ d := by
      have nd : (arrivals F s).Nodup := (slotsDistinct p).filter _
      simpa [g] using nd
    have ne := (arrival.mp ma).2.2.2
    have eq : signal F a = signal F d := by
      rcases forced (a:=a) (b':=d) (d:=d) p (y (by simp [g])) ma (by simp [g]) with h|h|h
      · exact h
      · exact h
      exact (ne (by simpa using h)).elim
    have st := equalStage p ma (by simp [g]) neq eq
    obtain ⟨w,a1,a2⟩ := laneStage p st ne
    exact .inr (.inl ⟨w,_,a1,a2,st,ne,by simp [g,eq]⟩)
  | [a,d,o] =>
    obtain ⟨_,st,⟨w,h,l⟩,v⟩ := threeThin p cap g
    rcases v with ⟨_,Y,b⟩|v
    · have ma : a ∈ arrivals F s := by simp [g]
      have e := b a ma
      have ne : signal F a ≠ 0 := (arrival.mp ma).2.2.2
      exact .inr (.inl ⟨w,Y,h,e ▸ l a ma,e ▸ st a ma,e ▸ ne,b⟩)
    exact .inr (.inr ⟨st,⟨w,h,l⟩,v⟩)
  | _::_::_::_::_ => simp [g] at n

/-- The two specified regional savings can be used in the same plan. -/
theorem aggregatePlan (p : Valid F) (d : Rate) (h : ∀ r, CanSave F r (d r)) :
    ∃ Q : Bundle.Plan, Q.root = F ∧ Bundle.Valid Q ∧
      Bundle.totalCost Q + (blocks.map d).sum ≤ routedCost F := by
  let P := fun r => Classical.choose (h r)
  have q (r) : (P r).root = F ∧ Bundle.Valid (P r) ∧
      d r + amountIn r (Bundle.size (P r)) ≤ amountIn r (Routes.size F) :=
    Classical.choose_spec (h r)
  let f := Bundle.size (Trail.bind F P)
  have u (r) : amountIn r f = amountIn r (Bundle.size (P r)) := by
    unfold amountIn
    congr 1;apply List.map_congr_left
    intro i _
    by_cases z : block i = r
    · simp [z,f,Bundle.size,Trail.bind]
    rw [if_neg z,if_neg z]
  have b (L : List Nat) :
      (L.map d).sum + (L.map fun r => amountIn r f).sum ≤
      (L.map fun r => amountIn r (Routes.size F)).sum := by
    induction L with
    | nil => simp
    | cons i L ih =>
      rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,u]
      have := (q i).2.2;omega
  have t := b blocks
  rw [Trail.account,Trail.account] at t
  refine ⟨Trail.bind F P,rfl,bindOK p (fun r => ⟨(q r).1,(q r).2.1⟩),?_⟩
  change kept F + (positions.map f).sum + (blocks.map d).sum ≤ routedCost F
  unfold routedCost;omega

theorem pairPlan (p : Valid F) (a : r ∈ blocks) (b : s ∈ blocks)
    (n : r ≠ s) (x : CanSave F r j1) (y : CanSave F s j2) : ∃ Q : Bundle.Plan,
      Q.root = F ∧ Bundle.Valid Q ∧ Bundle.totalCost Q + j1 + j2 ≤ routedCost F := by
  let d := fun i => (if i = r then j1 else 0) + (if i = s then j2 else 0)
  obtain ⟨Q,rq,vq,cap⟩ := aggregatePlan p d (by
    intro i;by_cases h : i = r
    · subst i;simpa [d,n] using x
    by_cases k : i = s
    · subst i;simpa [d,h] using y
    simp [d,h,k];exact oldCredit p ⟨_,Flow.ordinary p _,Nat.zero_le _⟩)
  have calc1 (i m : Nat) (u : i ∈ blocks) :
      (blocks.map fun j => if j = i then m else 0).sum = m := by
    simp [blocks] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [blocks]
  have add (L : List Nat) : (L.map d).sum = (L.map fun i => if i = r then j1 else 0).sum +
      (L.map fun i => if i = s then j2 else 0).sum := by
    induction L with
    | nil => rfl
    | cons i L ih => simp only [List.map_cons,List.sum_cons,ih];unfold d;omega
  refine ⟨Q,rq,vq,?_⟩
  rw [add,calc1 _ _ a,calc1 _ _ b] at cap;omega

theorem pairBudget (p : Valid F) (a : r ∈ blocks) (b : s ∈ blocks)
    (n : r ≠ s) (x : CanSave F r j1) (y : CanSave F s j2) : 88 + j1 + j2 ≤ routedCost F := by
  obtain ⟨Q,_,valid,h⟩ := pairPlan p a b n x y
  have := Bundle.cost88 valid;omega

theorem sparsePair (p : Valid F) (poor : ¬Bridge.Rich F) (a : r ∈ blocks) (b : s ∈ blocks)
    (n : r ≠ s) (x : CanSave F r j1) (y : CanSave F s j2) : 89 + j1 + j2 ≤ routedCost F := by
  obtain ⟨Q,eq,valid,h⟩ := pairPlan p a b n x y
  have one := Bridge.missing p (i:=1) (by decide) (fun l => poor ⟨1,.inl rfl,l⟩)
  have two := Bridge.missing p (i:=2) (by decide) (fun l => poor ⟨2,.inr rfl,l⟩)
  rw [← eq] at one two
  have : 89 ≤ Bundle.totalCost Q := Bundle.cost89missing valid one two;omega

theorem branchCredit (p : Valid F) (m : r ∈ branchBlocks F) : CanSave F r 3 := by
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have h : ¬Single F (atBlock r) ∨ Forked F r := of_decide_eq_true b
  have t := floorIn p r
  rwa [guaranteed,if_pos (of_decide_eq_true (List.mem_filter.mp a).2),if_pos h] at t

/-- Any other branch certifies this block's saving bound, even without
knowing how many blocks are affected. -/
theorem beside (p : Valid F) (c : routedCost F ≤ 94) (m : s ∈ affected F)
    (b : r ∈ branchBlocks F) (e : r ≠ s) :
    (∀ n, CanSave F s n → n ≤ 3) ∧ Shape F s := by
  have a := (List.mem_filter.mp (List.mem_filter.mp b).1).1
  have cap (n) (w : CanSave F s n) : n ≤ 3 := by
    have := pairBudget p a (List.mem_filter.mp m).1 e (branchCredit p b) w
    omega
  exact ⟨cap,shape p m cap⟩

theorem twoBranches (p : Valid F) (c : routedCost F ≤ 94) (br : 2 ≤ (branchBlocks F).length) :
    ∀ s ∈ affected F, (∀ n, CanSave F s n → n ≤ 3) ∧ Shape F s := by
  intro s m
  obtain ⟨r,b,e⟩ : ∃ r ∈ branchBlocks F, r ≠ s := by
    apply Classical.byContradiction;intro none
    have sub : branchBlocks F ⊆ [s] := by
      intro r a;rw [List.mem_singleton]
      exact Classical.byContradiction fun h => none ⟨r,a,h⟩
    have nd : (branchBlocks F).Nodup := ((show blocks.Nodup by decide).filter _).filter _
    have h : (branchBlocks F).length ≤ 1 := subLen nd sub
    omega
  exact beside p c m b e

theorem both94Exact (p : Valid F) (c : routedCost F = 94)
    (two : (affected F).length = 2) (br : (branchBlocks F).length = 2) :
    ∀ s ∈ affected F, CanSave F s 3 ∧ (∀ n, CanSave F s n → n ≤ 3) ∧ Shape F s := by
  intro s m
  have eq : (branchBlocks F).length = (affected F).length := br.trans two.symm
  unfold branchBlocks at eq
  have b : s ∈ branchBlocks F := List.mem_filter.mpr ⟨m,List.length_filter_eq_length_iff.mp eq _ m⟩
  exact ⟨branchCredit p b,twoBranches p (Nat.le_of_eq c) (Nat.le_of_eq br.symm) _ m⟩

theorem both94 (p : Valid F) (c : routedCost F = 94)
    (two : (affected F).length = 2) (br : (branchBlocks F).length = 2) :
    ∀ s ∈ affected F, (∀ n, CanSave F s n → n ≤ 3) ∧ Shape F s :=
  fun s m => (both94Exact p c two br s m).2

end
end MC.Cut.Strip.Fold.Triad.Beyond
