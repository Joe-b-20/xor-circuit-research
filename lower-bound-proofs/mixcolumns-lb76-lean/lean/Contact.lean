import Stable
import Count
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 2500000
variable {t : Bool} {gs : List Gate} {h j e d : Mask}

private theorem marking {l r : Word} (p : l.Perm r) (h s : Mask) :
    Sharing.flag h s l = Sharing.flag h s r := by
  apply Bool.eq_iff_iff.mpr
  simp only [Sharing.flag,Bool.and_eq_true,List.contains_iff_mem,p.mem_iff]

theorem readFlag {f : Mask → Bool} {a b c u v : Mask}
    (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag u v (eqn g))
    {g : Gate} (m : g ∈ gs) (p : (eqn g).Perm [a,b,c]) :
    (f a ^^ (f b ^^ f c)) = Sharing.flag u v [a,b,c] := by
  have r := tag g m
  rw [parity_perm p,marking p] at r
  simpa [parity] using r

private theorem solve {g : Gate} {a b c : Mask} (p : (eqn g).Perm [a,b,c]) :
    b = a ^^^ c := eqn_xor (p.trans (.swap _ _ _))

/-- Two different helpers cannot share two different even contacts. -/
theorem oneCommon (wf : wellFormed gs) (fr : Fresh gs)
    (hb : h ∉ core t) (jb : j ∉ core t) (hj : h ≠ j) (oh : oddMask h = true)
    (he : Touch gs (core t) h e) (hd : Touch gs (core t) h d)
    (je : Touch gs (core t) j e) (jd : Touch gs (core t) j d) : e = d := by
  obtain ⟨a,ha,g,mg,pg⟩ := he
  obtain ⟨b,mb,k,mk,pk⟩ := hd
  obtain ⟨c,mc,l,ml,pl⟩ := je
  obtain ⟨r,mr,n,mn,pn⟩ := jd
  have x := solve pg
  have y := solve pk
  have z := solve pl
  have w := solve pn
  have eq : a ^^^ b = c ^^^ r := by rw [x,y,z,w];bv_decide
  rcases sidon ha mb mc mr eq with u|u|u
  · rw [x,y] at u;exact (BitVec.xor_right_inj h).mp u
  · rw [x,z] at u;exact False.elim (hj (by bv_decide))
  rw [← u] at eq pn
  have eq' : b = c := by bv_decide
  rw [← eq'] at pl
  by_cases ed : e = d
  · exact ed
  have ab : a ≠ b := fun r => ed ((BitVec.xor_right_inj h).mp (x.symm.trans (r.trans y)))
  have ah : a ≠ h := fun r => hb (r ▸ ha)
  have bh : b ≠ h := fun r => hb (r ▸ mb)
  have evenE : oddMask e = false := by
    have := boundary_odd t _ ha;rw [x,odd_additive _ _,oh] at this;simpa using this
  have evenD : oddMask d = false := by
    have := boundary_odd t _ mb;rw [y,odd_additive _ _,oh] at this;simpa using this
  have de : d ≠ h := fun v => by rw [v,oh] at evenD; contradiction
  have eh : e ≠ h := fun v => by rw [v,oh] at evenE; contradiction
  have ae : a ≠ d := fun v => by rw [← v,boundary_odd t _ ha] at evenD; contradiction
  have ah' : a ≠ j := fun v => jb (v ▸ ha)
  obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag h a)
  have p := readFlag tag mg pg
  have q := readFlag tag mk pk
  have r := readFlag tag ml pl
  have s := readFlag tag mn pn
  simp [Sharing.flag,ah,ab,ae,hj,Ne.symm bh,Ne.symm de,Ne.symm eh,ah',Ne.symm ah] at p q r s
  bv_decide

private theorem sort3 (a b c : Mask) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    ∃ u v w : Mask, u < v ∧ v < w ∧ [u,v,w].Perm [a,b,c] := by
  by_cases p : a < b
  · by_cases q : b < c
    · exact ⟨a,b,c,p,q,.refl _⟩
    by_cases r : a < c
    · exact ⟨a,c,b,r,by bv_decide,.cons _ (.swap _ _ _)⟩
    exact ⟨c,a,b,by bv_decide,p,(List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))⟩
  by_cases q : a < c
  · exact ⟨b,a,c,by bv_decide,q,.swap _ _ _⟩
  by_cases r : b < c
  · exact ⟨b,c,a,r,by bv_decide,(List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)⟩
  exact ⟨c,b,a,by bv_decide,by bv_decide,
    (List.Perm.swap _ _ _).trans ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))⟩

def Witness3 (t : Bool) (gs : List Gate) (h e : Mask) (w : Word) :=
  ∃ a ∈ core t, ∃ b ∈ core t, ∃ c ∈ core t, w.Perm [a,b,c] ∧
    e = b ^^^ c ∧ ∃ g ∈ gs, ∃ l ∈ gs, (eqn g).Perm [h,a,e] ∧ (eqn l).Perm [b,c,e]

theorem witness3 (hb : h ∉ core t) (r : Represents gs (core t) e)
    (s : Touch gs (core t) h e) :
    ∃ w ∈ ((table (core t))[h]?).getD [], Witness3 t gs h e w := by
  obtain ⟨b,mb,c,mc,rfl,l,ml,pl⟩ := r
  obtain ⟨a,ma,g,mg,pg⟩ := s
  have eq := eqn_xor pg
  have ab : a ≠ b := fun i => hb ((show h = c by bv_decide).symm ▸ mc)
  have ac : a ≠ c := fun i => hb ((show h = b by bv_decide).symm ▸ mb)
  have bc : b ≠ c := fun i => hb ((show h = a by bv_decide).symm ▸ ma)
  obtain ⟨u,v,w,p,q,d⟩ := sort3 a b c ab ac bc
  have sub : [u,v,w] ⊆ core t := fun _ m => (show [a,b,c] ⊆ core t by
    simp [List.cons_subset,ma,mb,mc]) (d.mem_iff.mp m)
  refine ⟨[u,v,w],table_spec.mpr ⟨u,sub (by simp),v,sub (by simp),w,sub (by simp),p,q,?_,rfl⟩,
    a,ma,b,mb,c,mc,d,rfl,g,mg,l,ml,pg,pl⟩
  have f := xx_perm d
  simp only [xx,List.foldr_cons,List.foldr_nil,BitVec.xor_zero] at f
  rw [BitVec.xor_assoc,f,eq]

theorem readWitness {w : Word} (hb : h ∉ core t) (oh : oddMask h = true)
    (od : oddMask d = false) (r : Witness3 t gs h e w)
    {f : Mask → Bool} (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h d (eqn g)) :
    parity f w = (f h ^^ (d == e)) := by
  obtain ⟨a,ma,b,mb,c,mc,pt,rfl,g,mg,l,ml,pg,pl⟩ := r
  have ha : h ≠ a := fun i => hb (i.symm ▸ ma)
  have h1 : h ≠ b := fun i => hb (i.symm ▸ mb)
  have h2 : h ≠ c := fun i => hb (i.symm ▸ mc)
  have h3 : h ≠ b ^^^ c := by
    intro i;rw [i,odd_additive _ _,boundary_odd _ _ mb,boundary_odd _ _ mc] at oh;contradiction
  have dh : d ≠ h := fun i => by rw [i,oh] at od;contradiction
  have da : d ≠ a := fun i => by rw [i,boundary_odd _ _ ma] at od;contradiction
  have p := readFlag tag mg pg
  have q := readFlag tag ml pl
  have x : Sharing.flag h d [h,a,b ^^^ c] = (d == b ^^^ c) := by
    apply Bool.eq_iff_iff.mpr;simp [Sharing.flag,dh,da]
  have y : Sharing.flag h d [b,c,b ^^^ c] = false := by
    apply Bool.eq_false_iff.mpr;simp [Sharing.flag,h1,h2,h3]
  rw [x] at p
  rw [y] at q
  rw [parity_perm pt]
  simp only [parity,List.foldr_cons,List.foldr_nil,Bool.xor_false]
  bv_decide

theorem subLen {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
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

theorem contactWitness (wf : wellFormed gs) (fr : Fresh gs)
    (hb : h ∉ core t) (oh : oddMask h = true) {L : Word} (nd : L.Nodup)
    (all : ∀ e ∈ L, Represents gs (core t) e ∧ Touch gs (core t) h e) :
    ∃ W : List Word, W.Nodup ∧ W.length = L.length ∧
      ∀ w ∈ W, w ∈ ((table (core t))[h]?).getD [] ∧ ∃ e ∈ L, Witness3 t gs h e w := by
    induction L with
    | nil => exact ⟨[],by simp⟩
    | cons e es ih =>
      obtain ⟨ne,n⟩ := List.nodup_cons.mp nd
      obtain ⟨W,k,l,p⟩ := ih n (fun x m => all x (List.mem_cons_of_mem _ m))
      obtain ⟨r,s⟩ := all e List.mem_cons_self
      obtain ⟨w,m,b⟩ := witness3 hb r s
      refine ⟨w::W,List.nodup_cons.mpr ⟨?_,k⟩,by simp [l],?_⟩
      · intro i
        obtain ⟨_,d,j,o⟩ := p _ i
        obtain ⟨a,ha,c,hc,eq,_⟩ := r
        have ev : oddMask e = false := by
          rw [eq,odd_additive _ _,boundary_odd t _ ha,boundary_odd t _ hc];rfl
        obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag h e)
        have g := readWitness hb oh ev b tag
        rw [readWitness hb oh ev o tag] at g
        have v : e ≠ d := fun u => ne (u.symm ▸ j)
        cases y : f h <;> simp [y,v] at g
      · intro a u
        rcases List.mem_cons.mp u with rfl|u
        · exact ⟨m,e,List.mem_cons_self,b⟩
        obtain ⟨i,d,j,o⟩ := p _ u
        exact ⟨i,d,List.mem_cons_of_mem _ j,o⟩

theorem contactBounds (wf : wellFormed gs) (fr : Fresh gs)
    (hb : h ∉ core t) (oh : oddMask h = true) {L : Word} (nd : L.Nodup)
    (all : ∀ e ∈ L, Represents gs (core t) e ∧ Touch gs (core t) h e) :
    L.length ≤ 3 ∧ (L.length = 3 → Full gs (core t) h) := by
  let A := ((table (core t))[h]?).getD []
  obtain ⟨W,k,l,p⟩ := contactWitness wf fr hb oh nd all
  have a := subLen (ys := A) k fun w m => (p _ m).1
  have b : A.length ≤ 3 := multiplicity t h
  refine ⟨by omega,fun len => ⟨A,?_,?_⟩⟩
  · have size : A.length = 3 := by omega
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,beq_iff_eq.mpr size⟩
    unfold A at *
    cases q : (table (core t))[h]? with
    | none => simp [q] at size
    | some xs => simp
  · intro w m
    have inW : w ∈ W := by
      apply Classical.byContradiction;intro j
      have := subLen (ys:=A) (List.nodup_cons.mpr ⟨j,k⟩) (by
        intro v i;rcases List.mem_cons.mp i with rfl|i
        · exact m
        exact (p _ i).1)
      rw [List.length_cons] at this;omega
    obtain ⟨_,e,_,i,mi,j,mj,c,mc,p,rfl,g,mg,d,md,u,v⟩ := p _ inW
    exact ⟨i,mi,j,mj,c,mc,p,g,mg,d,md,u,v⟩
end MC.Reverse
