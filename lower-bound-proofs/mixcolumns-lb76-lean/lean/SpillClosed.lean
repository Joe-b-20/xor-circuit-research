import SpillThree
import ThreeMixed
import TrimAlternate
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {a b c : Gate}

theorem capThree {G : List Gate} (cap : G.length ≤ 3)
    (ma : a ∈ G) (mb : b ∈ G) (mc : c ∈ G) (nd : [a,b,c].Nodup)
    (mh : h ∈ G) : h = a ∨ h = b ∨ h = c := by
  apply Classical.byContradiction;intro n
  have u : 4 ≤ G.length := subLen (xs:=[h,a,b,c])
    (List.nodup_cons.mpr ⟨by simpa using n,nd⟩) (by simp [mh,ma,mb,mc])
  omega

theorem rootOfThree (p : Valid F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (nd : [a,b,c].Nodup) (h : hasParents c (val a) (val b)) :
    hasParents a (val a &&& M) (ext M a) := by
  have d : Child a c := (show EitherGate c (val a) (val b) from h).left
  have k := (mx ma).1;have v := (mx mc).1
  apply rootPair p w ma
  intro j m e
  rcases capThree cap ma mb mc nd m with rfl|rfl|rfl
  · exact Flow.irreflexive p k e
  · exact noBack p v k d e (h.eq.trans (BitVec.xor_comm ..))
  exact noCycle p k v d e

theorem foldImpossible (p : Trim.Timely F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3) (tr : Triple F B M)
    (m : g ∈ F) (s : a ∈ carriers F B M)
    (h : hasParents g (val a) (ext M a)) : False := by
  obtain ⟨l,x,r,y,d,t,nd,f,e,_⟩ := tr
  have lz : hasParents d (val l) (val r) := .inl ⟨f,e⟩
  have rz : hasParents d (val r) (val l) := .inr ⟨f,e⟩
  have rd : [r,l,d].Nodup := by simp at nd; simp [Ne.symm nd.1.1,nd.2,nd.1.2]
  have left := rootOfThree p.valid w cap x y t nd lz
  have right := rootOfThree p.valid w cap y x t rd rz
  have bad (k) (u : k ∈ carriers F B M) (q : hasParents k (val k &&& M) (ext M k))
      (j : hasParents g (val k) (ext M k)) : False := by
    have ch : Child k g := (show EitherGate g _ _ from j).left
    apply noCycle p.valid (mx u).1 m ch
    have eq : val g = val k &&& M := by rw [j.eq];unfold ext;bv_decide
    change val g = k.1 ∨ val g = k.2
    rw [eq]
    exact (show EitherGate k _ _ from q).left
  rcases capThree cap x y t nd s with a1|a1|a1 <;> subst a
  · exact bad _ x left h
  · exact bad _ y right h
  have u : ext M d = ext M l ^^^ ext M r := by unfold ext;rw [lz.eq];bv_decide
  rw [u] at h
  exact Trim.noFold p (mx x).1 (mx y).1 (mx t).1 m left right lz h

theorem noPairChild (p : Trim.Timely F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3) (tr : Triple F B M) (q : ¬Pairing F B M)
    (m : g ∈ F) (c : across F whole B g) (l : val g &&& M = val g)
    (s : a ∈ carriers F B M) (h : hasParents g (val a) y) : False := by
  have eq := h.eq
  have eq' : y &&& ~~~M = ext M a := by unfold ext;bv_decide
  by_cases z : y &&& M = 0
  · have u : y = ext M a := by bv_decide
    rw [u] at h
    exact foldImpossible p w cap tr m s h
  have u : y &&& M ≠ y := by have j := (mx s).2.2.2;bv_decide
  obtain ⟨b,t,d,_⟩ := mixedParent p.valid w m c
    (h.elim (fun z => .inr z.2.symm) (fun z => .inl z.1.symm)) u z
  subst y
  have ne : a ≠ b := by intro v;subst b;apply acrossNonzero p.valid c;rw [eq];simp
  rcases h with o|o
  · exact q ⟨a,s,b,t,ne,eq'.symm,.inr ⟨g,m,c,l,o⟩⟩
  exact q ⟨b,t,a,s,ne.symm,eq',.inr ⟨g,m,c,l,o⟩⟩

theorem closedThree (p : Trim.Timely F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3) (tr : Triple F B M) (q : ¬Pairing F B M)
    (m : g ∈ F) (t : across F whole B g) (l : val g &&& M = val g) :
    g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 := by
  have nz := acrossNonzero p.valid t
  by_cases y : g.1 &&& M = g.1
  · exact ⟨y,by unfold val at l;bv_decide⟩
  exfalso
  by_cases z : g.1 &&& M = 0
  · have u : g.2 &&& M ≠ g.2 := by unfold val at l;bv_decide
    have v : g.2 &&& M ≠ 0 := by unfold val at l nz;bv_decide
    obtain ⟨a,h,e,_⟩ := mixedParent p.valid w m t (.inr rfl) u v
    exact noPairChild p w cap tr q m t l h (y:=g.1) (.inr ⟨rfl,e.symm⟩)
  obtain ⟨a,h,e,_⟩ := mixedParent p.valid w m t (.inl rfl) y z
  exact noPairChild p w cap tr q m t l h (y:=g.2) (.inl ⟨e.symm,rfl⟩)
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
