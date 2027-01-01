import AtlasProof
import Clashes
import BoundaryLoad
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.PrivateHelper
set_option maxHeartbeats 3300000
variable {t : Bool} {gs : List Gate} {D : Diagram} {a b c d x h l : Mask} {L : Needs} {K : Word}

theorem longer (b : Mask) (v : Word) (s : (insertBit b v).length = v.length + 1) :
    (insertBit b v).Perm (b::v) := by
  induction v with
  | nil => exact List.Perm.refl _
  | cons a v ih =>
    rw [insertBit] at s ⊢
    by_cases e : b = a
    · simp [e] at s;omega
    rw [if_neg e] at s ⊢
    by_cases k : b < a
    · rw [if_pos k]
    rw [if_neg k] at s ⊢
    simp only [List.length_cons] at s
    exact (List.Perm.cons _ (ih (by omega))).trans (.swap _ _ _)

def Demands (t : Bool) (gs : List Gate) (x : Mask) (K : Word) :=
  x ∈ core t ∧ ∃ g ∈ gs, ∃ y ∈ K, oddMask y = true ∧ ∃ z, oddMask z = false ∧
    (eqn g).Perm [x,y,z]

theorem needWord (m : h ∈ neighbors t gs l) {w : Word} (i : w ∈ cluster t gs l h)
    (s : w.length = 4) (p : x ∈ w.erase (h ^^^ l)) :
    Demands t gs x (h::(w.erase (h ^^^ l)).erase x) := by
  obtain ⟨e,me,rfl⟩ := List.mem_map.mp i
  obtain ⟨b,_,g,_,pg,v,q,eq⟩ := (picked m me).1
  obtain ⟨a,ma,c,mc,d,md,perm,rfl,u,mu,r,mr,pu,pr⟩ := q
  have y : h ^^^ l = b := by have := eqn_xor pg;bv_decide
  rw [eq] at s
  rw [eq,y] at p ⊢
  have sz : v.length = 3 := perm.length_eq
  have w := (longer b v (by omega)).erase b
  rw [List.erase_cons_head] at w
  have z := w.trans perm
  have oe := listedEven (linkMem.mp me).1
  have ne : c ≠ d := by
    intro r
    have f := eqn_xor pu
    exact (helperOk (neighborOK m).1).1 ((show h = a by bv_decide).symm ▸ ma)
  rcases (show x = a ∨ x = c ∨ x = d by simpa using z.mem_iff.mp p) with rfl|rfl|rfl
  · exact ⟨ma,u,mu,h,List.mem_cons_self,(helperOk (neighborOK m).1).2,_,oe,pu.trans (.swap _ _ _)⟩
  · exact ⟨mc,r,mr,d,List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne.symm).mpr
      (z.mem_iff.mpr (by simp))),boundary_odd _ _ md,_,oe,pr⟩
  exact ⟨md,r,mr,c,List.mem_cons_of_mem _ ((List.mem_erase_of_ne ne).mpr
    (z.mem_iff.mpr (by simp))),boundary_odd _ _ mc,_,oe,pr.trans (.swap _ _ _)⟩

theorem needAt (a : Live t gs D) (m : (x,K) ∈ needs D) : Demands t gs x K := by
  obtain ⟨⟨h,C⟩,i,u⟩ := List.mem_flatMap.mp m
  obtain ⟨v,w⟩ := a.2.2 _ i
  rcases List.mem_cons.mp u with e|e
  · obtain ⟨b,mb,g,mg,pg⟩ := (neighborOK v).2.2
    have y : h ^^^ D.2.1 = b := by
      have : h = b ^^^ D.2.1 := eqn_xor pg
      bv_decide
    change (x,K) = (h ^^^ D.2.1,[h]) at e
    rw [y] at e
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
    exact ⟨mb,g,mg,h,List.mem_cons_self,(helperOk (neighborOK v).1).2,_,(unlisted a.1).1,
      pg.trans (.swap _ _ _)⟩
  obtain ⟨q,n,f⟩ := List.mem_flatMap.mp e
  split at f
  · rename_i sz
    obtain ⟨u,mu,z⟩ := List.mem_map.mp f
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj z
    exact needWord v (w.subset n) sz mu
  contradiction

theorem disjointNeed {g k : Gate} {U V : Word} {u v : Mask}
    (s : separate U V) (i : a ∈ U) (j : b ∈ V) (ob : oddMask b = true)
    (ou : oddMask u = false) (pg : (eqn g).Perm [x,a,u]) (pk : (eqn k).Perm [x,b,v]) :
    g ≠ k := by
  rintro rfl
  have e := (pg.symm.trans pk).cons_inv
  have h : b = a ∨ b = u := by simpa using e.mem_iff.mpr (List.mem_cons_self : b ∈ [b,v])
  rcases h with rfl | rfl
  · have := List.all_eq_true.mp s _ i
    simp [j] at this
  rw [ob] at ou;contradiction

theorem many {G : List Gate} (nd : G.Nodup) (sub : G ⊆ gs) (all : ∀ g ∈ G, x ∈ eqn g) :
    G.length ≤ degreeAt gs x := by
  induction gs generalizing G with
  | nil => simp at sub; simp [sub]
  | cons g gs ih =>
    have s : G.erase g ⊆ gs := by
      intro h i
      exact (List.mem_cons.mp (sub (List.mem_of_mem_erase i))).resolve_left
        (fun e => nd.not_mem_erase (show g ∈ G.erase g from e ▸ i))
    have r := ih (nd.erase _) s (fun u i => all u (List.mem_of_mem_erase i))
    simp only [degreeAt,List.flatMap_cons,List.count_append] at r ⊢
    by_cases m : g ∈ G
    · rw [List.length_erase_of_mem m] at r
      have := List.count_pos_iff.mpr (all _ m)
      omega
    rw [List.erase_of_not_mem m] at r
    omega

theorem hot (sub : ∀ x K, (x,K) ∈ L → Demands t gs x K)
    (s : overTwo (here L x)) : x ∈ core t ∧ 3 ≤ degreeAt gs x := by
  have get (U) (m : U ∈ here L x) : Demands t gs x U := by
    obtain ⟨⟨y,V⟩,i,rfl⟩ := List.mem_map.mp m
    obtain ⟨p,r⟩ := List.mem_filter.mp i
    have e : y = x := beq_iff_eq.mp r
    subst y;exact sub _ _ p
  obtain ⟨U,i,p⟩ := List.any_eq_true.mp s
  obtain ⟨V,j,q⟩ := List.any_eq_true.mp p
  obtain ⟨f,w⟩ := Bool.and_eq_true_iff.mp q
  obtain ⟨W,k,r⟩ := List.any_eq_true.mp w
  obtain ⟨g,h⟩ := Bool.and_eq_true_iff.mp r
  obtain ⟨mx,A,mA,a,ia,_,u,ou,pA⟩ := get U i
  obtain ⟨_,B,mB,b,ib,ob,v,ov,pB⟩ := get V j
  obtain ⟨_,C,mC,c,ic,oc,z,_,pC⟩ := get W k
  have ab := disjointNeed f ia ib ob ou pA pB
  have ac := disjointNeed g ia ic oc ou pA pC
  have bc := disjointNeed h ib ic oc ov pB pC
  refine ⟨mx,many (G:=[A,B,C]) (by simp [ab,ac,bc]) (by simp [mA,mB,mC]) ?_⟩
  simp [pA.mem_iff,pB.mem_iff,pC.mem_iff]
end MC.Lane
