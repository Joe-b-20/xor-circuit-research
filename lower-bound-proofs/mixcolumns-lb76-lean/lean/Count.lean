import Sharing

/-! Each full helper requires three distinct represented labels, all
of which are unavailable to every other full helper, even on other edges. -/
namespace MC.Sharing

def xx (xs : Word) : Mask := xs.foldr (· ^^^ ·) 0#32

private theorem left_comm (x y z : Mask) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]

theorem xx_perm {a b : Word} (p : a.Perm b) : xx a = xx b := by
  unfold xx
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.foldr_cons, ih]
  | swap => simp only [List.foldr_cons, left_comm]
  | trans _ _ ih jh => exact ih.trans jh

theorem eqn_xor {g : Gate} {x y z : Mask} (hg : (eqn g).Perm [x,y,z]) :
    x = y ^^^ z := by
  have q := xx_perm hg
  change g.1 ^^^ (g.2 ^^^ ((g.1 ^^^ g.2) ^^^ 0#32)) = x ^^^ (y ^^^ (z ^^^ 0#32)) at q
  rw [BitVec.xor_zero,← BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero] at q
  apply (BitVec.xor_right_inj x).mp
  rw [BitVec.xor_self,q]

theorem exclusive {gs : List Gate} {tr : Bool} {h u e : Mask}
    (hw : wellFormed gs = true) (fresh : Fresh gs)
    (fh : Full gs (core tr) h) (fu : Full gs (core tr) u)
    (a : Touch gs (core tr) h e) (b : Touch gs (core tr) u e) : h = u := by
  obtain ⟨i,hi,g,_,pg⟩ := a
  obtain ⟨j,hj,k,_,pk⟩ := b
  apply Classical.byContradiction
  intro he
  apply nonadjacent hw fresh he fh fu
  rw [eqn_xor pg,eqn_xor pk,BitVec.xor_assoc,left_comm e j,
    BitVec.xor_self,BitVec.xor_zero]
  exact in_pairs hi hj

def Represents (gs : List Gate) (B : Word) (e : Mask) : Prop :=
  ∃ b ∈ B, ∃ c ∈ B, e = b ^^^ c ∧ ∃ k ∈ gs, (eqn k).Perm [b,c,e]

private theorem distinct (tr : Bool) :
    ((fullRows (core tr)).all fun p => decide p.2.flatten.Nodup) = true := by
  cases tr <;> native_decide

private theorem gather {gs : List Gate} {B : Word} {h : Mask} {ts : List Word}
    (nd : ts.flatten.Nodup) (ht : ∀ t ∈ ts, Realized gs B h t) :
    ∃ es : Word, es.Nodup ∧ es.length = ts.length ∧
      ∀ e ∈ es, Represents gs B e ∧ Touch gs B h e ∧ h ^^^ e ∈ ts.flatten := by
  induction ts with
  | nil => exact ⟨[],by simp⟩
  | cons t ts ih =>
    obtain ⟨_,nd',dis⟩ := List.nodup_append.mp nd
    obtain ⟨es,de,le,he⟩ := ih nd' (fun v m => ht v (List.mem_cons_of_mem t m))
    obtain ⟨a,ha,b,hb,c,hc,pt,g,hg,k,hk,pg,pk⟩ := ht t List.mem_cons_self
    have mat : h ^^^ (b ^^^ c) ∈ t := by
      rw [eqn_xor pg,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
      exact pt.mem_iff.mpr (by simp)
    refine ⟨(b ^^^ c)::es,List.nodup_cons.mpr ⟨?_,de⟩,by simp [le],?_⟩
    · intro hm
      exact dis _ mat _ (he _ hm).2.2 rfl
    · intro e hm
      rw [List.flatten_cons]
      rcases List.mem_cons.mp hm with rfl | he'
      · exact ⟨⟨b,hb,c,hc,rfl,k,hk,pk⟩,⟨a,ha,g,hg,pg⟩,List.mem_append.mpr (.inl mat)⟩
      · obtain ⟨r,s,m⟩ := he _ he'
        exact ⟨r,s,List.mem_append.mpr (.inr m)⟩

theorem pack {gs : List Gate} {tr : Bool} {hs : Word}
    (hw : wellFormed gs = true) (fr : Fresh gs)
    (nh : hs.Nodup) (all : ∀ h ∈ hs, Full gs (core tr) h) :
    ∃ es : Word, es.Nodup ∧ es.length = 3 * hs.length ∧
      ∀ e ∈ es, Represents gs (core tr) e ∧ ∃ h ∈ hs, Touch gs (core tr) h e := by
  induction hs with
  | nil => exact ⟨[],by simp⟩
  | cons h hs ih =>
    obtain ⟨nh,nd⟩ := List.nodup_cons.mp nh
    have rest := fun x (m : x ∈ hs) => all x (List.mem_cons_of_mem h m)
    obtain ⟨es,de,le,he⟩ := ih nd rest
    have fh := all h List.mem_cons_self
    obtain ⟨ts,ht,ha⟩ := fh
    have nt : ts.flatten.Nodup :=
      of_decide_eq_true (List.all_eq_true.mp (distinct tr) _ ht)
    have lt : ts.length = 3 := beq_iff_eq.mp (List.mem_filter.mp ht).2
    obtain ⟨fs,df,lf,hf⟩ := gather nt ha
    refine ⟨fs ++ es,List.nodup_append.mpr ⟨df,de,?_⟩,by
      rw [List.length_append,le,lf,lt,List.length_cons]; omega,?_⟩
    · intro x hx y hy xy
      subst y
      obtain ⟨_,u,hu,t⟩ := he _ hy
      have eq := exclusive hw fr (all h List.mem_cons_self) (rest _ hu) (hf _ hx).2.1 t
      exact nh (eq.symm ▸ hu)
    · intro e m
      rcases List.mem_append.mp m with mf | me
      · obtain ⟨r,t,_⟩ := hf _ mf
        exact ⟨r,h,List.mem_cons_self,t⟩
      · obtain ⟨r,u,hu,t⟩ := he _ me
        exact ⟨r,u,List.mem_cons_of_mem h hu,t⟩

theorem length_le {xs ys : Word} (nd : xs.Nodup) (sub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have hx := sub _ List.mem_cons_self
    have he := ih (ys := ys.erase x) nd (by
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.mem_cons_of_mem x hy)))
    rw [List.length_erase_of_mem hx] at he
    have pos := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

/-- In the usual notation, 3 n₃ ≤ p. The list ps can be *any* cover of
the represented labels, and hs any collection of different full helpers. -/
theorem three_per_full {gs : List Gate} {tr : Bool} {hs ps : Word}
    (hw : wellFormed gs = true) (fr : Fresh gs)
    (nh : hs.Nodup) (all : ∀ h ∈ hs, Full gs (core tr) h)
    (cover : ∀ e, Represents gs (core tr) e → e ∈ ps) :
    3 * hs.length ≤ ps.length := by
  obtain ⟨es,nd,le,hit⟩ := pack hw fr nh all
  rw [← le]
  exact length_le nd fun e m => cover e (hit _ m).1

/-- Every improvement can be made fresh while preserving the improvement.
The packing inequality then holds for every choice of helpers and cover. -/
theorem candidate {gs : List Gate} (hc : Computes gs) (small : gs.length ≤ 87) :
    ∃ ts, Computes ts ∧ Fresh ts ∧ ts.length ≤ 87 ∧
      ∀ (hs ps : Word), hs.Nodup → (∀ h ∈ hs, Full ts (core false) h) →
        (∀ e, Represents ts (core false) e → e ∈ ps) → 3 * hs.length ≤ ps.length := by
  obtain ⟨ts,ht,nt,lt⟩ := prune_computes hc
  exact ⟨ts,ht,nt,Nat.le_trans lt small,fun _ _ => three_per_full ht.1 nt⟩

#print axioms MC.Sharing.perturb
#print axioms MC.Sharing.multiplicity
#print axioms MC.Sharing.nonadjacent
#print axioms MC.Sharing.three_per_full
#print axioms MC.Sharing.candidate
end MC.Sharing
