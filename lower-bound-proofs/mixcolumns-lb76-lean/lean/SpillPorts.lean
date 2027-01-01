import SpillBudget
import ChainLocal
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {I : Word} {a b c : Gate}

theorem freePeer (m : g ∈ F) (u : across F whole B g) : val g ∈ free F B :=
  List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
    ⟨m,decide_eq_true (.inr (acrossIff.mp u).2.2)⟩)))

theorem freePair (p : Valid F) (t : b ∈ carriers F B M)
    (d : Child a b ∨ ∃ g ∈ F, across F whole B g ∧ val g &&& M = val g ∧
       g.1 = val a ∧ g.2 = val b) :
    val a ^^^ val b ∈ free F B := by
  rcases d with child|⟨g,m,c,_,x,y⟩
  · obtain ⟨u,v,_⟩ := mx t
    have l (x) (e : x = b.1 ∨ x = b.2) : x ∈ free F B := by
      by_cases s : x ∈ stage F
      · exact (outsideOK p B).2.1 (List.mem_cons_of_mem _ s)
      obtain ⟨j,m,rfl,c,_⟩ := acrossParent p u v e s
      exact freePeer m c
    rcases child with i|i
    · rw [i,show b.1 ^^^ val b = b.2 by unfold val;bv_decide]
      exact l _ (.inr rfl)
    rw [i,show b.2 ^^^ val b = b.1 by unfold val;bv_decide]
    exact l _ (.inl rfl)
  rw [←x,←y]
  exact freePeer m c

theorem boundedLocal (p : Least F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 2) (r : reaches F B x) (n : x ∉ stage F)
    (e : x &&& M ≠ x) : ∀ y, port F B y → y &&& M = y := by
  obtain ⟨_,⟨a,ma,b,mb,ne,_,d⟩,_,er,_⟩ := rigidPair p w r n e cap
  have pair (g : Gate) (j : g ∈ carriers F B M) : g = a ∨ g = b := by
    apply Classical.byContradiction;intro v
    have p1 : g ≠ a := fun h => v (.inl h)
    have p2 : g ≠ b := fun h => v (.inr h)
    have u : 3 ≤ (carriers F B M).length := subLen (xs:=[g,a,b])
      (by simp [p1,p2,ne]) (by simp [j,ma,mb])
    omega
  intro y v
  apply Classical.byContradiction;intro bad
  obtain ⟨t,mt,yt⟩ := missingBit bad
  obtain ⟨z,h,zt,k⟩ := toggleBlocker ⟨p.valid.ok,p.shortest⟩ w v t mt yt
  have cover (q) (aq : port F B q) (s : (q : Mask).getLsbD t = true) :
      q = val a ∨ q = val b := by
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
    rcases pair _ (mix im c u o) with rfl|rfl <;> simp
  have b := freePair p.valid mb d
  apply k
  rcases cover z h zt with i|i <;> rcases cover y v yt with j|j <;> rw [i,j]
  · simp [free]
  · exact b
  · rw [BitVec.xor_comm];exact b
  simp [free]

theorem topLocal (p : Least F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 2)
    (m : g ∈ F) (c : across F whole B g)
    (top : ∀ j ∈ F, across F whole B j → val g ≠ j.1 ∧ val g ≠ j.2) :
    val g &&& M = val g := by
  obtain ⟨n,r,_⟩ := acrossIff.mp c
  apply Classical.byContradiction;intro bad
  exact bad ((topOfCut p m c top).elim (boundedLocal p w cap r n bad _) (w.outputs _))

#print axioms topLocal
/-- A nonlocal stage operand also creates a nonlocal nonstage ancestor
    since the other operand is either projected away, fixed, or itself dirty. -/
theorem portsLocal (p : Least F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 2) :
    ∀ y, port F B y → y &&& M = y := by
  by_cases q : ∃ x, reaches F B x ∧ x ∉ stage F ∧ x &&& M ≠ x
  · obtain ⟨x,r,n,a⟩ := q
    exact boundedLocal p w cap r n a
  have localOrZero (x) (r : reaches F B x) : x &&& M = x ∨ x &&& M = 0 := by
    by_cases n : x ∈ stage F
    · exact (stageProject p.valid w (List.mem_cons_of_mem 0 n)).symm
    exact .inl (Classical.byContradiction (fun e => q ⟨x,r,n,e⟩))
  intro y a
  obtain ⟨_,g,m,j⟩ := a
  obtain ⟨u,h⟩ := List.mem_filter.mp m
  have v : val g ∉ stage F := by
    intro t
    simp [wanted,t] at h
  have r := remnantReaches p m
  have k : val g &&& M = val g := Classical.byContradiction (fun e => q ⟨_,r,v,e⟩)
  obtain ⟨i,s,b,z⟩ := r
  have d : sees F (block i) g := decide_eq_true ⟨v,i,s,by simp,z⟩
  obtain ⟨o,m1,_⟩ := seenPlace.mp d
  have nz := Flow.nonzero p.valid m1
  have t := follow u (show reaches F B (val g) from ⟨i,s,b,z⟩)
  have l := localOrZero _ t.1
  have e := localOrZero _ t.2
  unfold val at k nz
  rcases j with rfl|rfl <;> bv_decide

theorem internalLocal (p : Least F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 2) (m : g ∈ remnant F B) :
    g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 ∧ val g &&& M = val g := by
  have h := propagate (D:=fun x => x &&& M = x) ⟨p.valid.ok,p.shortest⟩ B
    (portsLocal p w cap) (by intro a b s t;bv_decide) g m
  exact ⟨h.1,h.2,by unfold val;bv_decide⟩

#print axioms portsLocal
#print axioms internalLocal
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
