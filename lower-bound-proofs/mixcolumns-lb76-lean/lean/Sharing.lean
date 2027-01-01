import Triples

namespace MC.Sharing
set_option maxHeartbeats 1500000

/-- The helper h and a boundary signal a share a gate whose third
signal is the label e. Another gate pairs b and c with this same e.
Permutations allow any position for the result in either equation. -/
def Realized (gs : List Gate) (B : Word) (h : Mask) (t : Word) : Prop :=
  ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, t.Perm [a,b,c] ∧
    ∃ g ∈ gs, ∃ k ∈ gs, (eqn g).Perm [h,a,b ^^^ c] ∧ (eqn k).Perm [b,c,b ^^^ c]

def Full (gs : List Gate) (B : Word) (h : Mask) : Prop :=
  ∃ ts, (h,ts) ∈ fullRows B ∧ ∀ t ∈ ts, Realized gs B h t

def Touch (gs : List Gate) (B : Word) (h e : Mask) : Prop :=
  ∃ a ∈ B, ∃ g ∈ gs, (eqn g).Perm [h,a,e]

def flag (h s : Mask) (w : Word) : Bool := w.contains h && w.contains s

private theorem flag_perm {w v : Word} (p : w.Perm v) (h s : Mask) :
    flag h s w = flag h s v := by
  apply Bool.eq_iff_iff.mpr
  simp only [flag,Bool.and_eq_true,List.contains_iff_mem,p.mem_iff]

private theorem xor_four (p q r s v z : Bool)
    (f : (p ^^ (q ^^ v)) = z) (g : (r ^^ (s ^^ v)) = false) :
    (q ^^ (r ^^ s)) = (p ^^ z) := by
  cases p <;> cases q <;> cases r <;> cases s <;> cases v <;> simp_all

private theorem triple_rule {gs : List Gate} {B : Word} {h u : Mask}
    {t : Word}
    (hb : h ∉ B) (hp : h ∉ pairs B)
    (ht : Realized gs B u t) :
    ∃ a ∈ t, a ∈ B ∧ ∃ b ∈ B, ∃ c ∈ B, ∀ (s : Mask) (f : Mask → Bool),
      (∀ g ∈ gs, parity f (eqn g) = flag h s (eqn g)) → parity f t = (f u ^^ flag h s [u,a, b ^^^ c]) := by
  obtain ⟨a,ha,b,hb',c,hc,pt,g,hg,k,hk,pg,pk⟩ := ht
  refine ⟨a,pt.mem_iff.mpr (by simp),ha,b,hb',c,hc,?_⟩
  intro s f hf
  have X := hf g hg
  have Y := hf k hk
  rw [parity_perm pg,flag_perm pg] at X
  rw [parity_perm pk,flag_perm pk] at Y
  have no : flag h s [b,c,b ^^^ c] = false := by
    apply Bool.eq_false_iff.mpr
    intro hh
    have mem := List.contains_iff_mem.mp ((Bool.and_eq_true _ _).mp hh).1
    rcases List.mem_cons.mp mem with e | hm
    · exact hb (e.symm ▸ hb')
    rcases List.mem_cons.mp hm with e | hm
    · exact hb (e.symm ▸ hc)
    rcases List.mem_cons.mp hm with e | hm
    · exact hp (e.symm ▸ in_pairs hb' hc)
    · contradiction
  rw [no] at Y
  rw [parity_perm pt]
  simp only [parity,List.foldr_cons,List.foldr_nil,Bool.xor_false] at X Y ⊢
  exact xor_four _ _ _ _ _ _ X Y


private theorem pair_free (tr : Bool) :
    ((core tr).all fun x => !(pairs (core tr)).contains x) = true := by
  cases tr <;> native_decide

private theorem not_flagged {h s a b c u : Mask} {B : Word}
    (hu : h ≠ u) (hb : h ∉ B) (hp : h ∉ pairs B) (ha : a ∈ B)
    (h1 : b ∈ B) (h2 : c ∈ B) : flag h s [u,a,b ^^^ c] = false := by
  have x : h ≠ a := fun e => hb (e.symm ▸ ha)
  have y : h ≠ b ^^^ c := fun e => hp (e.symm ▸ in_pairs h1 h2)
  apply Bool.eq_false_iff.mpr
  simp [flag, hu,x,y]

/-- Four actual representations whose boundary multisets cancel would
also cancel under every perturbation. Flagging a single incidence rules
this out. -/
theorem no_rectangle {gs : List Gate} {tr : Bool} {h u : Mask} {A B C D : Word}
    (hw : wellFormed gs = true) (fresh : Fresh gs)
    (hu : h ≠ u) (hb : h ∉ core tr) (hp : h ∉ pairs (core tr))
    (ha : Realized gs (core tr) h A) (hb' : Realized gs (core tr) h B)
    (hc : Realized gs (core tr) u C) (hd : Realized gs (core tr) u D)
    (disj : ∀ s ∈ A, s ∉ B) (perm : (A ++ B).Perm (C ++ D)) : False := by
  obtain ⟨s,sa,sb,_,_,_,_,pa⟩ := triple_rule hb hp ha
  obtain ⟨t,tb,_,j,hj,k,hk,pb⟩ := triple_rule hb hp hb'
  obtain ⟨i,_,ih,l,hl,m,hm,pc⟩ := triple_rule hb hp hc
  obtain ⟨n,_,nh,o,ho,p,hp',pd⟩ := triple_rule hb hp hd
  obtain ⟨f,hf⟩ := perturb hw fresh (flag h s)
  have X := parity_perm perm f
  rw [parity_append,parity_append,pa s f hf,pb s f hf,pc s f hf,pd s f hf,
      not_flagged hu hb hp ih hl hm,not_flagged hu hb hp nh ho hp'] at X
  have st : s ≠ t := fun e => disj s sa (e.symm ▸ tb)
  have sh : s ≠ h := fun e => hb (e ▸ sb)
  have sj : s ≠ j ^^^ k := by
    have hs := List.all_eq_true.mp (pair_free tr) _ sb
    intro e
    have hh : s ∈ pairs (core tr) := e.symm ▸ in_pairs hj hk
    simp [hh] at hs
  have on (v : Mask) : flag h s [h,s,v] = true := by simp [flag]
  have off : flag h s [h,t,j ^^^ k] = false := by
    apply Bool.eq_false_iff.mpr
    simp [flag,sh,st,sj]
  rw [on,off] at X
  cases e : f h <;> simp [e] at X

/-- Full helpers cannot differ by a boundary pair, in either orientation. -/
theorem nonadjacent {gs : List Gate} {tr : Bool} {h u : Mask}
    (hw : wellFormed gs = true) (fresh : Fresh gs) (hu : h ≠ u)
    (fh : Full gs (core tr) h) (fu : Full gs (core tr) u) :
    h ^^^ u ∉ pairs (core tr) := by
  rintro he
  obtain ⟨xs,hx,ax⟩ := fh
  obtain ⟨ys,hy,ay⟩ := fu
  have hx' := List.all_eq_true.mp ((Bool.and_eq_true _ _).mp (checked tr)).2 _ hx
  simp only [Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem] at hx'
  obtain ⟨⟨hp,hb⟩,all⟩ := hx'
  have q := List.all_eq_true.mp all _ hy
  simp only [Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem] at q
  have p := q.resolve_left (fun h => h.elim hu (fun hn => hn he))
  obtain ⟨a,ma,xa⟩ := List.any_eq_true.mp p
  obtain ⟨b,mb,xb⟩ := List.any_eq_true.mp xa
  obtain ⟨ab,xb⟩ := (Bool.and_eq_true _ _).mp xb
  obtain ⟨c,mc,xc⟩ := List.any_eq_true.mp xb
  obtain ⟨d,md,perm⟩ := List.any_eq_true.mp xc
  apply no_rectangle hw fresh hu hb hp (ax _ ma) (ax _ mb) (ay _ mc) (ay _ md)
    _ (of_decide_eq_true perm)
  intro s hs
  have h' := List.all_eq_true.mp ab _ hs
  simpa using h'

end MC.Sharing
