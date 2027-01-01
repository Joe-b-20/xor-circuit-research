import ExtTriple
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate}

def shearAt (i : Nat) (T x : Mask) := if x.getLsbD i then x ^^^ T else x

theorem shearAdd (i : Nat) (T x y : Mask) :
    shearAt i T (x ^^^ y) = shearAt i T x ^^^ shearAt i T y := by
  unfold shearAt
  rw [BitVec.getLsbD_xor]
  cases x.getLsbD i <;> cases y.getLsbD i <;> simp <;> bv_decide

theorem shearFixed (v : M.getLsbD i = false) (f : x &&& M = x) (T : Mask) :
    shearAt i T x = x := by
  have a := congrArg (fun y => y.getLsbD i) f
  simp [v] at a
  simp [shearAt,a]

theorem bitOff (u : x ≠ 0) (v : x &&& M = 0) :
    ∃ i, x.getLsbD i ∧ M.getLsbD i = false := by
  apply Classical.byContradiction;intro n
  apply u;apply BitVec.eq_of_getLsbD_eq
  intro i _
  have e := congrArg (fun y => y.getLsbD i) v
  simp only [BitVec.getLsbD_and] at e
  have q : (0:Mask).getLsbD i = false := by simp
  rw [q] at e ⊢
  change _ = false
  apply Bool.eq_false_iff.mpr;intro a
  simp [a] at e
  exact n ⟨i,a,e⟩

theorem shearFailure (p : Least F) (w : Window B M)
    (e : F.filter (across F whole B) = [c,b,a]) (d : TripleShape F M a b c)
    (T : Mask) (pivot : val a ^^^ T ∈ 0 :: stage F ∧ val b ^^^ T ∈ 0 :: stage F ∧
      val c ^^^ T ∈ 0 :: stage F) :
    outsideStage F B M (exterior M (val a)) ∧
      exterior M (val a) ^^^ T ∉ 0 :: stage F := by
  let t := exterior M (val a)
  obtain ⟨i,o,f⟩ := bitOff (M:=M) d.same.1 (by unfold exterior;bv_decide)
  have shared (g) (m : g ∈ F) (k : across F whole B g) : shearAt i T (val g) ∈ 0 :: stage F := by
    have q : g ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨m,k⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at q
    obtain ⟨l,r⟩ : exterior M (val g) = t ∧ val g ^^^ T ∈ 0 :: stage F := by
      rcases q with rfl|rfl|rfl
      · exact ⟨d.same.2.2,pivot.2.2⟩
      · exact ⟨d.same.2.1,pivot.2.1⟩
      exact ⟨rfl,pivot.1⟩
    have u : (exterior M (val g)).getLsbD i := l.symm ▸ o
    simp [exterior,f] at u
    rw [shearAt,if_pos u];exact r
  apply Classical.byContradiction;intro n
  refine noEraseCut p (B:=B) (by simp [bridges,e]) (shearAt i T) (shearAdd i T)
    (fun x m => shearFixed f (w.outputs x m) T) ?_ shared
  intro x m s
  by_cases q : x &&& M = x
  · rw [shearFixed f q];exact s
  have v : outsideStage F B M x := ⟨m,s,q⟩
  have b := extClosed p w e d v
  subst x
  rw [shearAt,if_pos o]
  exact Classical.byContradiction (fun y => n ⟨v,y⟩)

structure ForcedChain (F : List Gate) (B : Nat → Bool) (M : Mask) (a b c : Gate)
    : Prop extends TripleShape F M a b c where
  link : ∃ y ∈ stage F, hasParents c (val b) y ∧ y &&& M = y
  source : outsideStage F B M (exterior M (val a))
  only : ∀ x, outsideStage F B M x → x = exterior M (val a)
  one : (erased F B M).length = 1
  middle : val b &&& M ∉ 0 :: stage F

theorem forceChain (p : Least F) (w : Window B M) (cap : bridges F B ≤ 3)
    (live : 2 ≤ ((F.filter (across F whole B)).filter (changedLive M)).length) :
    ∃ a b c, F.filter (across F whole B) = [c,b,a] ∧ ForcedChain F B M a b c := by
  obtain ⟨a,b,c,e,d⟩ := threeShape p w cap live
  obtain ⟨u,f,t,h,eq,ru,_,zt,_⟩ := d.mix
  obtain ⟨x,m,l,_⟩ := d.next
  obtain ⟨y,n,j,k⟩ := d.last
  have ab : val a ^^^ val b = x := by rw [l.eq];bv_decide
  have ba : val b ^^^ val a = x := by rw [l.eq];bv_decide
  have j' : hasParents c (val b) y := by
    rcases j with j|j
    · have ca : val c ^^^ val a = y := by rw [j.eq];bv_decide
      have z := (shearFailure p w e d (val a) ⟨by rw [show val a ^^^ val a = 0 by bv_decide];exact List.mem_cons_self,
        by rw [ba];exact List.mem_cons_of_mem _ m,by rw [ca];exact List.mem_cons_of_mem _ n⟩).2
      have v : exterior M (val a) ^^^ val a = u := by unfold exterior;rw [eq.eq];bv_decide
      exact (z (by rw [v];exact List.mem_cons_of_mem _ f)).elim
    exact j
  have cb : val c ^^^ val b = y := by rw [j'.eq];bv_decide
  obtain ⟨src,fail⟩ := shearFailure p w e d (val b)
    ⟨by rw [ab];exact List.mem_cons_of_mem _ m,
     by rw [show val b ^^^ val b = 0 by bv_decide];exact List.mem_cons_self,
     by rw [cb];exact List.mem_cons_of_mem _ n⟩
  have loss : (erased F B M).length = 1 := by
    obtain ⟨g,r,_⟩ := erasedReader p w src
    have := List.length_pos_of_mem r
    have := smallLoss p w e d
    omega
  have mid : val b &&& M ∉ 0 :: stage F := by
    rw [←d.same.2.1,show exterior M (val b) ^^^ val b = val b &&& M by unfold exterior;bv_decide] at fail
    exact fail
  exact ⟨a,b,c,e,d,⟨y,n,j',k⟩,src,fun _ => extClosed p w e d,loss,mid⟩
#print axioms forceChain
end
end MC.Cut.Strip.Fold.Triad.Core
