import SixForms
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000

theorem numberBy {α β : Type} [DecidableEq β] {A : List α} {B : List β}
    (nd : A.Nodup) (P : α → β → Prop) (all : ∀ x ∈ A, ∃ y ∈ B, P x y)
    (uniq : ∀ x ∈ A, ∀ z ∈ A, ∀ y, P x y → P z y → x = z) : A.length ≤ B.length := by
  induction A generalizing B with
  | nil => simp
  | cons x A ih =>
    obtain ⟨nx,d⟩ := List.nodup_cons.mp nd
    obtain ⟨y,m,p⟩ := all x List.mem_cons_self
    have t := ih (B:=B.erase y) d (by
      intro z i
      obtain ⟨u,j,r⟩ := all z (List.mem_cons_of_mem _ i)
      have ne : u ≠ y := by
        rintro rfl
        have := uniq x List.mem_cons_self z (List.mem_cons_of_mem _ i) u p r
        exact nx (this.symm ▸ i)
      exact ⟨u,(List.mem_erase_of_ne ne).mpr j,r⟩)
      (fun a i b j => uniq a (List.mem_cons_of_mem _ i) b (List.mem_cons_of_mem _ j))
    rw [List.length_erase_of_mem m] at t
    have := List.length_pos_of_mem m
    rw [List.length_cons]
    omega

variable {t : Bool} {gs : List Gate} {h j e l d : Mask} {w : Word}
theorem offWitness (hb : h ∉ core t) (oh : oddMask h = true)
    (r : Witness3 t gs j e w) (ne : h ≠ j)
    {f : Mask → Bool} (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h d (eqn g)) :
    parity f w = f j := by
  obtain ⟨a,ma,b,mb,c,mc,pt,rfl,g,mg,k,mk,pg,pk⟩ := r
  have ha : h ≠ a := fun i => hb (i.symm ▸ ma)
  have h1 : h ≠ b := fun i => hb (i.symm ▸ mb)
  have h2 : h ≠ c := fun i => hb (i.symm ▸ mc)
  have h3 : h ≠ b ^^^ c := by
    intro i;rw [i,odd_additive _ _,boundary_odd _ _ mb,boundary_odd _ _ mc] at oh;contradiction
  have p := readFlag tag mg pg
  have q := readFlag tag mk pk
  have x : Sharing.flag h d [j,a,b ^^^ c] = false := by
    apply Bool.eq_false_iff.mpr;simp [Sharing.flag,ne,ha,h3]
  have y : Sharing.flag h d [b,c,b ^^^ c] = false := by
    apply Bool.eq_false_iff.mpr;simp [Sharing.flag,h1,h2,h3]
  rw [x] at p
  rw [y] at q
  rw [parity_perm pt]
  simp only [parity,List.foldr_cons,List.foldr_nil,Bool.xor_false]
  bv_decide

def Connects (t : Bool) (gs : List Gate) (l : Mask) (p : Mask × Mask) (w : Word) :=
  ∃ b ∈ core t, ∃ g ∈ gs, (eqn g).Perm [p.1,b,l] ∧
    ∃ v, Witness3 t gs p.1 p.2 v ∧ w = insertBit b v

theorem evaluateContact (m : l ∈ absent t gs) (md : d ∈ listed t gs)
    (mh : h ∈ helpers t gs) (mj : j ∈ helpers t gs)
    (r : Connects t gs l (j,e) w)
    {f : Mask → Bool} (tag : ∀ g ∈ gs, parity f (eqn g) = Sharing.flag h d (eqn g)) :
    parity f w = (f l ^^ (h == j && d == e)) := by
  obtain ⟨b,mb,g,mg,pg,v,s,rfl⟩ := r
  have od := listedEven md
  have dj : d ≠ j := fun u => by rw [u,(helperOk mj).2] at od;contradiction
  have db : d ≠ b := fun u => by rw [u,boundary_odd _ _ mb] at od;contradiction
  have dl : d ≠ l := by
    intro u;subst d
    have := (List.mem_filter.mp m).2
    simp [md] at this
  have x : Sharing.flag h d [j,b,l] = false := by
    apply Bool.eq_false_iff.mpr;simp [Sharing.flag,dj,db,dl]
  have z := readFlag tag mg pg
  change (f j ^^ (f b ^^ f l)) = Sharing.flag h d [j,b,l] at z
  rw [x] at z
  rw [insertEval]
  obtain ⟨a,o⟩ := helperOk mh
  change Witness3 t gs j e v at s
  by_cases same : h = j
  · subst j
    rw [readWitness a o od s tag,beq_self_eq_true,Bool.true_and]
    bv_decide
  rw [offWitness a o s same tag,show (h == j) = false by simp [same],Bool.false_and]
  bv_decide

noncomputable section
open Classical

def neighbors (t : Bool) (gs : List Gate) (l : Mask) :=
  (helpers t gs).filter fun h => decide (2 ≤ rCount t gs h ∧ Touch gs (core t) h l)

theorem neighborOK (m : h ∈ neighbors t gs l) :
    h ∈ helpers t gs ∧ 2 ≤ rCount t gs h ∧ Touch gs (core t) h l :=
  ⟨(List.mem_filter.mp m).1,of_decide_eq_true (List.mem_filter.mp m).2⟩

theorem sixClaims (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs) :
    (claims t gs (neighbors t gs l)).length ≤ 6 ∧
    (neighbors t gs l ≠ [] → bill t l = []) := by
  let N := neighbors t gs l
  let V := six (buildForms (forms t)) l
  have gen (h : Mask) (mh : h ∈ N) :
      bill t l = [] ∧ ∀ e ∈ repLinks t gs h, ∃ w ∈ V, Connects t gs l (h,e) w := by
    obtain ⟨i,k,b,mb,g,mg,p⟩ := neighborOK mh
    obtain ⟨hb,oh⟩ := helperOk i
    have eq : h ^^^ b = l := by have := eqn_xor p;bv_decide
    have all (d) (md : d ∈ repLinks t gs h) : Represents gs (core t) d ∧ Touch gs (core t) h d :=
      ⟨listedRep (linkMem.mp md).1,(linkMem.mp md).2⟩
    obtain ⟨W,n,z,q⟩ := contactWitness (L:=repLinks t gs h) wf fr hb oh ((listedND wf fr t).filter _) all
    have bound := subLen n fun w mw => (q w mw).1
    unfold rCount at k
    have size : 2 ≤ (((table (core t))[h]?).getD []).length := by omega
    constructor
    · obtain ⟨v,mv⟩ := List.exists_mem_of_length_pos (show 0<W.length by omega)
      exact eq ▸ (formEntry size (q v mv).1 mb).2
    intro e me
    obtain ⟨v,mv,r⟩ := witness3 hb (all e me).1 (all e me).2
    have a := (formEntry size mv mb).1
    rw [eq] at a
    exact ⟨_,a,b,mb,g,mg,p,v,r,rfl⟩
  have parts {x : Mask × Mask} (m : x ∈ claims t gs N) :
      x.1 ∈ N ∧ x.2 ∈ repLinks t gs x.1 := by
    obtain ⟨h,i,j⟩ := List.mem_flatMap.mp m
    obtain ⟨d,k,rfl⟩ := List.mem_map.mp j
    exact ⟨i,k⟩
  have n : N.Nodup := ((ndOdd fr).filter _).filter _
  constructor
  · refine Nat.le_trans (m:=V.length) (numberBy (claimsND wf fr t n) (Connects t gs l)
      (fun x u => (gen x.1 (parts u).1).2 _ (parts u).2) ?_) (List.length_take_le ..)
    rintro ⟨h,d⟩ i ⟨j,e⟩ k w p q
    have mh := (neighborOK (parts i).1).1
    have mj := (neighborOK (parts k).1).1
    have md := (linkMem.mp (parts i).2).1
    obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag h d)
    have v := evaluateContact m md mh mh p tag
    have u := evaluateContact m md mh mj q tag
    have eq : (h == j && d == e) = true := by
      rw [u] at v
      cases i : f l <;> simp [i] at v <;> simp [v]
    obtain ⟨a,b⟩ := (Bool.and_eq_true _ _).mp eq
    rw [beq_iff_eq.mp a,beq_iff_eq.mp b]
  intro ne
  obtain ⟨x,i⟩ := List.exists_mem_of_ne_nil _ ne
  exact (gen x i).1
end
end MC.Reverse
