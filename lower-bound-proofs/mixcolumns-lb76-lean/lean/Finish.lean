import Walk
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000
variable {A B : Board} {ds : List Gate} {s : Int}

private theorem lift_left (w : Mask × Mask) (A B : Board) :
    left (w::A) ⊻ left (w::B) = left A ⊻ left B := by
  funext i
  change (piece w.1 (oddMask w.2) i ^^ left A i ^^ (piece w.1 (oddMask w.2) i ^^ left B i)) =
    (left A i ^^ left B i)
  generalize piece w.1 (oddMask w.2) i = p
  generalize left A i = q;generalize left B i = r
  cases p <;> cases q <;> cases r <;> decide

theorem lift_right (w : Mask × Mask) (A B : Board) :
    right (w::A) ⊻ right (w::B) = right A ⊻ right B := by
  have z := lift_left w.swap (A.map Prod.swap) (B.map Prod.swap)
  have sw (A : Board) : left (A.map Prod.swap) = right A := by
    funext x; simp [left,right,List.foldr_map]
  rw [← sw,← sw,← sw,← sw];exact z

theorem carry (w : Mask × Mask) (e : Exchange A B [] ds 0 s) :
    Exchange (w::A) (w::B) [] ds 0 s := by
  constructor
  · rw [lift_left];exact e.forward
  · rw [lift_right];exact e.back
  · intro i;exact congrArg (fun v => (if w.1.getLsbD i then w.2 else 0) ^^^ v) (e.matrix i)
  · intro seed wf m
    simp only [side,List.map_cons,List.cons_subset] at m
    obtain ⟨k,h,u⟩ := e.build seed wf m.2
    exact ⟨k,List.cons_subset.mpr ⟨u m.1,h⟩,u⟩

theorem unitFacts : ∀ x ∈ inputs, ∃ i ∈ List.range 32,
    x.getLsbD i = true ∧ ∀ y ∈ inputs, y ≠ x → y.getLsbD i = false := by
  have h : inputs.all fun x => (List.range 32).any fun i =>
      x.getLsbD i && inputs.all fun y => (y == x) || !(y.getLsbD i) := by decide +kernel
  simp only [List.all_eq_true,List.any_eq_true,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq,Bool.not_eq_true'] at h
  intro x m
  obtain ⟨i,hi,e,q⟩ := h _ m
  exact ⟨i,hi,e,fun y n ne => (q _ n).resolve_left ne⟩

theorem vanish {A : Board} {i : Nat} (h : ∀ w ∈ A, w.1.getLsbD i = false) :
    pull A i = 0 := by
  induction A with
  | nil => rfl
  | cons w A ih =>
    have old := ih (fun y m => h y (List.mem_cons_of_mem _ m))
    change (if w.1.getLsbD i then w.2 else 0) ^^^ pull A i = 0
    simp [h _ List.mem_cons_self,old]

def primary (A : Board) := A.map Prod.fst

theorem nilRecord {f : Vector} {U : Word} (r : Record [] f U) : U = [] := by
  cases r; rfl

theorem finish (t : Bool) (A B : Board) (on : onWires A (primary B))
    (sub : primary B ⊆ inputs) (nd : (primary B).Nodup)
    (odd : ∀ w ∈ B, oddMask w.2 = true) (eq : ∀ i, pull A i = pull B i) :
    ∃ ds s, Exchange A B [] ds 0 s ∧ History A B [] ds ∧ ds.length + B.length = A.length ∧
      bank t A ≤ s + 3 * (B.length : Int) ∧
      (bank t A = s + 3 * (B.length : Int) → s = 12*X ds + 10*Y ds ∧ Y ds = 0) ∧
      0 ≤ Y ds ∧
      ∀ f, 4*Y ds + 6*(fBank t f A - 2*fBank t f B) ≤ s + 3 * (B.length : Int) - bank t A := by
  induction B generalizing A with
  | nil =>
    have z : A = [] := by cases A with
      | nil => rfl
      | cons w ws => exact (List.not_mem_nil (on w List.mem_cons_self)).elim
    subst A
    exact ⟨[],0,triv _,⟨[],[],Flow.perm (.refl _),by simp⟩,rfl,by simp [bank,X,Y,fBank]⟩
  | cons w B ih =>
    obtain ⟨v,a⟩ := w
    have ov : oddMask a = true := odd _ List.mem_cons_self
    obtain ⟨nv,nb⟩ := List.nodup_cons.mp nd
    have mv : v ∈ inputs := sub List.mem_cons_self
    obtain ⟨i,_,hit,miss⟩ := unitFacts v mv
    obtain ⟨xs,Q,h,rest⟩ := divide v A
    have oQ : onWires Q (primary B) := by
      intro x m
      exact (List.mem_cons.mp (on _ (h.mem_iff.mpr (List.mem_append.mpr (.inr m))))).resolve_left (rest _ m)
    have subB : primary B ⊆ inputs := fun _ m => sub (List.mem_cons_of_mem _ m)
    have zero : pull B i = 0 := by
      apply vanish
      intro x m
      have p : x.1 ∈ primary B := List.mem_map.mpr ⟨x,m,rfl⟩
      exact miss _ (subB p) (fun e => nv (e ▸ p))
    have zero' := vanish (A:=Q) (i:=i) (fun x m => miss _ (subB (oQ x m)) (rest _ m))
    have atV : pull A i = a := by
      rw [eq]
      change (if v.getLsbD i then a else 0) ^^^ pull B i = a
      simp [hit,zero]
    have pos : 0 < xs.length := by
      apply Nat.pos_of_ne_zero
      intro z
      have := List.eq_nil_of_length_eq_zero z; subst xs
      have r : A.Perm Q := h
      have u := (permute r).matrix i
      rw [atV,zero'] at u
      rw [u] at ov
      exact (by decide +kernel : oddMask 0 ≠ true) ov
    obtain ⟨r,L,n,b,m,xx,yy,⟨V,fl⟩,root⟩ := combo v Q xs pos
    have stage := m.before h
    have rEq := stage.matrix i
    change pull A i = (if v.getLsbD i then r else 0) ^^^ pull Q i at rEq
    simp only [atV,hit,zero'] at rEq
    simp at rEq
    subst r
    have eqQ (j : Nat) : pull Q j = pull B j :=
      (BitVec.xor_right_inj (if v.getLsbD j then a else 0)).mp
        ((stage.matrix j).symm.trans (eq j))
    obtain ⟨ds,u,e,⟨U,W,tail,prev⟩,l,kq⟩ := ih Q oQ subB nb (fun x m => odd _ (List.mem_cons_of_mem _ m)) eqQ
    have bridge := stage.next (carry (v,a) e)
    have kv : kind t v = K.boundary := (kindB t _).mpr (List.mem_append.mpr (.inl mv))
    have hlen := h.length_eq
    rw [List.length_append,bundle,List.length_map] at hlen
    have kp : 0 < k xs := by unfold bit at b;rw [ov,Bool.toNat_true] at b;omega
    have d := lowerGain t v a xs pos b (fun _ => kp)
    rw [ov,kv,show adjustment t K.boundary true = -3 by cases t <;> decide] at d
    have hb : hFlag t v = 0 := by simp [hFlag,kv,counted]
    simp only [hb,Int.mul_zero] at d
    refine ⟨ds++L,_,bridge,?_,?_,?_⟩
    · have eq : U = [] := nilRecord tail.front
      subst U
      have allFlow := (fl.before h).next (tail.carry (v,a))
      simp only [List.append_nil] at allFlow
      refine ⟨_,_,allFlow,?_⟩
      intro x m ox
      rw [List.map_append] at m
      rcases List.mem_append.mp m with old|new
      · exact List.mem_cons_of_mem _ (prev x old ox)
      rw [root _ new ox]
      exact List.mem_cons_self
    · rw [List.length_cons,List.length_append];omega
    · rw [bank_perm t h,bank_bundle,kv,List.length_cons,X_append,Y_append]
      constructor
      · omega
      constructor
      · intro tight
        have tail := kq.2.1 (by omega)
        have group := d.2 (by omega)
        omega
      have delta := margin t v a xs pos b (fun _ => kp)
      rw [ov,kv,show adjustment t K.boundary true = -3 by cases t <;> decide] at delta
      simp only [hb,Int.mul_zero] at delta
      constructor
      · omega
      intro f
      have tail := kq.2.2.2 f
      have group := delta.2 f
      rw [fBank_perm t f h,fBank_bundle,fBank_cons]
      omega

#print axioms MC.Reverse.finish
end MC.Reverse
