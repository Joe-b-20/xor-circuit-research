import SpillPorts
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

theorem allOrPair (p : Valid F) (w : Window B M) (m : g ∈ altered F B M)
    (q : ¬Pairing F B M) : allMixed M g := by
  obtain ⟨t,c,z,l⟩ := members m
  obtain ⟨x,y,h⟩ := of_decide_eq_true z
  by_cases u : g.1 &&& M = g.1
  · obtain ⟨a,v,k,d⟩ := mixedParent p w t c (.inr rfl) (h.resolve_left (not_not.mpr u)) y
    have n : val g &&& M ≠ val g := by
      have := h.resolve_left (not_not.mpr u)
      unfold val;bv_decide
    exact False.elim (q ⟨a,v,g,mix t c l n,d,by unfold ext;rw [k];unfold val;bv_decide,.inl (.inr k)⟩)
  obtain ⟨a,v,k,d⟩ := mixedParent p w t c (.inl rfl) u x
  by_cases j : g.2 &&& M = g.2
  · have n : val g &&& M ≠ val g := by unfold val;bv_decide
    exact False.elim (q ⟨a,v,g,mix t c l n,d,by unfold ext;rw [k];unfold val;bv_decide,.inl (.inl k)⟩)
  obtain ⟨b,f,e,r⟩ := mixedParent p w t c (.inr rfl) j y
  have ne : a ≠ b := by
    intro z;subst b;have h := k.symm.trans e
    apply l;unfold val;bv_decide
  apply decide_eq_true
  refine ⟨u,j,?_⟩
  intro clean
  exact q ⟨a,v,b,f,ne,by unfold ext;rw [k,e];unfold val at clean;bv_decide,
      .inr ⟨g,t,c,clean,k.symm,e.symm⟩⟩

theorem noPairBudget (p : Least F) (w : Window B M)
    (r : reaches F B x) (n : x ∉ stage F) (e : x &&& M ≠ x) (q : ¬Pairing F B M) :
    3 * ((erased F B M).length + 1) ≤ (edges (carriers F B M)).length := by
  have b := incidenceBound p.valid w
  rw [triples,List.filter_eq_self.mpr (fun _ m => allOrPair p.valid w m q)] at b
  have t := displace p w r n e
  omega

theorem triangleRigid (p : Least F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3) (r : reaches F B x) (n : x ∉ stage F)
    (e : x &&& M ≠ x) (q : ¬Pairing F B M) :
    Triple F B M ∧ (carriers F B M).length = 3 ∧ erased F B M = [] ∧
      (altered F B M).length = 1 := by
  have t := (localDependency p w r n e).resolve_left q
  have z : (carriers F B M).length = 3 := by
    obtain ⟨a,u,b,v,g,m,d,_⟩ := t
    have y := subLen (ys:=carriers F B M) d (by simp [u,v,m])
    simp at y;omega
  have b := incidenceBound p.valid w
  rw [triples,List.filter_eq_self.mpr (fun _ m => allOrPair p.valid w m q)] at b
  have j := edgeLength (carriers F B M);rw [z] at j
  have h := displace p w r n e
  exact ⟨t,z,List.length_eq_zero_iff.mp (by omega),by omega⟩

theorem trianglePorts (p : Least F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3) (r : reaches F B x) (n : x ∉ stage F)
    (e : x &&& M ≠ x) (q : ¬Pairing F B M) :
    ∀ y, port F B y → y &&& M = y := by
  obtain ⟨⟨a,ma,b,mb,d,md,nd,da,db,_⟩,_,er,_⟩ := triangleRigid p w cap r n e q
  have pair (g : Gate) (j : g ∈ carriers F B M) : g = a ∨ g = b ∨ g = d := by
    apply Classical.byContradiction;intro v
    have u : 4 ≤ (carriers F B M).length := subLen (xs:=[g,a,b,d])
      (List.nodup_cons.mpr ⟨by simpa using v,nd⟩) (by simp [j,ma,mb,md])
    omega
  intro y v
  apply Classical.byContradiction;intro bad
  obtain ⟨t,mt,yt⟩ := missingBit bad
  obtain ⟨z,h,zt,k⟩ := toggleBlocker ⟨p.valid.ok,p.shortest⟩ w v t mt yt
  have cover (q) (aq : port F B q) (s : (q : Mask).getLsbD t = true) :
      q = val a ∨ q = val b ∨ q = val d := by
    have o : q &&& M ≠ q := by
      intro u;have := congrArg (fun x : Mask => x.getLsbD t) u
      simp [s,mt] at this
    obtain ⟨src,g,m,l⟩ := aq
    have n : Core.live F M g := by
      apply Classical.byContradiction;intro no
      have y : g ∈ erased F B M := List.mem_filter.mpr ⟨m,by simp [no]⟩
      rw [er] at y;contradiction
    obtain ⟨x1,x2,_⟩ := of_decide_eq_true n
    have u : q &&& M ≠ 0 := by rcases l with rfl|rfl;exact x1;exact x2
    have q0 : q ∉ 0 :: stage F := fun j => o ((stageProject p.valid w j).resolve_left u)
    obtain ⟨i,im,rfl,c⟩ := sharedSource p B q src ⟨g,m,l⟩ q0
    rcases pair _ (mix im c u o) with rfl|rfl|rfl <;> simp
  have fa := freePeer (mx ma).1 (mx ma).2.1
  have fb := freePeer (mx mb).1 (mx mb).2.1
  have fd := freePeer (mx md).1 (mx md).2.1
  have E : val d = val a ^^^ val b := by rw [val,da,db]
  have zero : 0#32 ∈ free F B := by simp [free]
  have ab : val a ^^^ val b = val d := E.symm
  have ba : val b ^^^ val a = val d := by bv_decide
  have ad : val a ^^^ val d = val b := by bv_decide
  have bd : val b ^^^ val d = val a := by bv_decide
  have da : val d ^^^ val a = val b := by bv_decide
  have db : val d ^^^ val b = val a := by bv_decide
  apply k
  rcases cover z h zt with i|i|i <;> rcases cover y v yt with j|j|j <;> rw [i,j] <;>
    simp [ab,ba,ad,bd,da,db,zero,fa,fb,fd]
#print axioms trianglePorts
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
