import Model

/-!
An XOR transposition principle for rectangular binary maps. A request pairs
a forward wire with its accumulated reverse label. At a gate, merge every
request for its result, then send two copies to the operands. Each merge
costs one reverse XOR and removes one request. No assumption on fanout,
nonzero labels or uniqueness of forward wires is needed.
-/
namespace MC.QuietTranspose
set_option maxHeartbeats 2500000
set_option maxRecDepth 8000

abbrev Requests := List (Mask × Mask)
variable {F T : List Gate} {R : Requests} {K : List Mask}

def read (j : Nat) : Requests → Mask
  | [] => 0
  | (x,y) :: r => (if x.getLsbD j then y else 0) ^^^ read j r

private def fold : Requests → Mask
  | [] => 0
  | (_,y) :: r => y ^^^ fold r

private def done (R : Requests) (T : List Gate) := ∀ p ∈ R, p.2 ∈ wires T
private def covered (R : Requests) (F : List Gate) := ∀ p ∈ R, p.1 ∈ wires F

private theorem combine (wt : wellFormed T) (d : done R T) (ne : R ≠ []) :
    ∃ U, wellFormed U ∧ wires T ⊆ wires U ∧ fold R ∈ wires U ∧
      U.length + 1 ≤ T.length + R.length := by
  induction R with
  | nil => contradiction
  | cons p R ih =>
    obtain ⟨x,y⟩ := p
    have e : y ∈ wires T := d _ List.mem_cons_self
    by_cases h : R = []
    · subst R
      exact ⟨T,wt,List.Subset.refl _,by simpa [fold] using e,by simp⟩
    obtain ⟨U,u,s,k,b⟩ := ih (fun _ m => d _ (List.mem_cons_of_mem _ m)) h
    exact ⟨(y,fold R)::U,wf_cons.mpr ⟨⟨s e,k⟩,u⟩,
      fun _ m => List.mem_cons_of_mem _ (s m),List.mem_cons_self,by simp; omega⟩

private def hits (x : Mask) (R : Requests) := R.filter (fun p => p.1 == x)
private def rest (x : Mask) (R : Requests) := R.filter (fun p => p.1 != x)

private theorem splitRead (j : Nat) (x : Mask) (R : Requests) :
    read j R = (if x.getLsbD j then fold (hits x R) else 0) ^^^ read j (rest x R) ∧
    R.length = (hits x R).length + (rest x R).length := by
  induction R with
  | nil => simp [read,fold,hits,rest]
  | cons p R ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨e,l⟩ := ih
    by_cases t : a = x
    · subst a
      simp only [read,hits,rest,List.filter_cons,beq_self_eq_true,bne_self_eq_false,
        if_true,Bool.false_eq_true,if_false,fold,List.length_cons] at *
      constructor
      · cases h : x.getLsbD j <;> simp [h,e] at * <;> simp [BitVec.xor_assoc]
      omega
    have u : (a == x) = false := by simpa using t
    have v : (a != x) = true := bne_iff_ne.mpr t
    simp only [read,hits,rest,List.filter_cons,u,v,Bool.false_eq_true,
      if_true,if_false,List.length_cons] at *
    constructor
    · rw [e,←BitVec.xor_assoc, BitVec.xor_comm (if a.getLsbD j then b else 0),BitVec.xor_assoc]
    omega

private theorem walk (wf : wellFormed F) (wt : wellFormed T) (d : done R T) (c : covered R F) :
    ∃ U S, wellFormed U ∧ done S U ∧ covered S [] ∧
      U.length + S.length ≤ T.length + R.length + F.length ∧
      ∀ j, read j S = read j R := by
  induction F generalizing R T with
  | nil => exact ⟨T,R,wt,d,c,Nat.le_refl _, fun _ => rfl⟩
  | cons g F ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    have tail : covered (rest (val g) R) F := by
      intro p m
      obtain ⟨s,h⟩ := List.mem_filter.mp m
      exact (List.mem_cons.mp (c _ s)).resolve_left (bne_iff_ne.mp h)
    by_cases z : hits (val g) R = []
    · have old : covered R F := by
        intro p m
        refine (List.mem_cons.mp (c _ m)).resolve_left ?_
        intro e
        have : p ∈ hits (val g) R := List.mem_filter.mpr ⟨m,beq_iff_eq.mpr e⟩
        simp [z] at this
      obtain ⟨U,S,u,s,a,k,b⟩ := ih w wt d old
      exact ⟨U,S,u,s,a,by simp only [List.length_cons];omega,b⟩
    let y := fold (hits (val g) R)
    obtain ⟨V,v,m,n,k⟩ := combine wt (R := hits (val g) R)
      (fun _ h => d _ (List.mem_filter.mp h).1) z
    let P := (g.1,y)::(g.2,y)::rest (val g) R
    have newD : done P V := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact n
      rcases List.mem_cons.mp h with rfl|h
      · exact n
      exact m (d _ (List.mem_filter.mp h).1)
    have newC : covered P F := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl|h
      · exact l
      rcases List.mem_cons.mp h with rfl|h
      · exact r
      exact tail _ h
    obtain ⟨U,S,u,s,a,b,t⟩ := ih w v newD newC
    refine ⟨U,S,u,s,a,?_,?_⟩
    · have := (splitRead 0 (val g) R).2
      simp only [P,List.length_cons] at b ⊢
      omega
    intro j
    rw [t,(splitRead j (val g) R).1]
    simp only [P,y,read,val,BitVec.getLsbD_xor]
    cases g.1.getLsbD j <;> cases g.2.getLsbD j <;> simp [← BitVec.xor_assoc]

private theorem bitUnit {i j : Nat} (hj : j < 32) :
    (unit i).getLsbD j = decide (i = j) := by
  apply Bool.eq_iff_iff.mpr
  simp [unit,hj]
  omega

private theorem boundary (c : covered R []) {j : Nat} (h : j < 32) :
    read j R = fold (hits (unit j) R) := by
  have tab : ∀ x ∈ inputs, x.getLsbD j = (x == unit j) := by
    intro x m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rw [bitUnit h]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_eq,beq_iff_eq]
    refine ⟨fun e => by rw [e],?_⟩
    intro e
    have z := congrArg (fun t => BitVec.getLsbD t j) e
    simp [bitUnit h] at z
    exact z
  induction R with
  | nil => rfl
  | cons p R ih =>
    obtain ⟨x,y⟩ := p
    have k : x ∈ inputs := c _ List.mem_cons_self
    have t := ih (fun _ m => c _ (List.mem_cons_of_mem _ m))
    rw [read,tab _ k,t]
    cases e : x == unit j <;> simp [hits,fold,e]

private theorem finish {J : List Nat} (wt : wellFormed T) (d : done R T)
    (c : covered R []) (nd : J.Nodup) (range : ∀ j ∈ J, j < 32)
    (nz : ∀ j ∈ J, read j R ≠ 0) :
    ∃ U, wellFormed U ∧ wires T ⊆ wires U ∧
      (∀ j ∈ J, read j R ∈ wires U) ∧ U.length + J.length ≤ T.length + R.length := by
  induction J generalizing R T with
  | nil => exact ⟨T,wt,List.Subset.refl _,by simp,by simp⟩
  | cons i J ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    have b := range i List.mem_cons_self
    have z : hits (unit i) R ≠ [] := by
      intro h
      exact nz i List.mem_cons_self (by rw [boundary c b,h]; rfl)
    obtain ⟨V,v,m,n,k⟩ := combine wt (R := hits (unit i) R)
      (fun _ h => d _ (List.mem_filter.mp h).1) z
    have rb : ∀ j ∈ J, j < 32 := fun _ h => range _ (List.mem_cons_of_mem _ h)
    have e (j) (h : j ∈ J) : read j R = read j (rest (unit i) R) := by
      have ij : i ≠ j := fun w => no (w.symm ▸ h)
      rw [(splitRead j (unit i) R).1,bitUnit (rb _ h)]
      simp [ij]
    obtain ⟨U,u,s,t,a⟩ := ih v (R := rest (unit i) R)
      (fun _ h => m (d _ (List.mem_filter.mp h).1))
      (fun _ h => c _ (List.mem_filter.mp h).1) nd rb
      (fun j h => by rw [← e j h]; exact nz _ (List.mem_cons_of_mem _ h))
    refine ⟨U,u,List.Subset.trans m s,?_,?_⟩
    · intro j h
      rcases List.mem_cons.mp h with h|h
      · rw [h,boundary c b]; exact s n
      rw [e j h];exact t j h
    have := (splitRead i (unit i) R).2
    rw [List.length_cons]
    omega

/-- Transpose only the requested coordinates of an arbitrary XOR circuit.
    This is valid even when the submitted circuit has other outputs. -/
theorem transpose {J : List Nat} (wf : wellFormed F) (sub : R.map Prod.fst ⊆ wires F)
    (units : R.map Prod.snd ⊆ inputs) (nd : J.Nodup) (range : ∀ j ∈ J, j < 32)
    (nz : ∀ j ∈ J, read j R ≠ 0) :
    ∃ U, wellFormed U ∧ (∀ j ∈ J, read j R ∈ wires U) ∧
      U.length + J.length ≤ F.length + R.length := by
  obtain ⟨T,S,t,d,c,b,a⟩ := walk wf (T := []) (R := R) rfl
    (fun _ m => units (List.mem_map_of_mem m)) (fun _ m => sub (List.mem_map_of_mem m))
  obtain ⟨U,u,_,k,l⟩ := finish t d c nd range (by intro j m; rw [a];exact nz j m)
  exact ⟨U,u,fun j h => by rw [← a];exact k j h, by simp at b; omega⟩

end MC.QuietTranspose
