import PieceSpare
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4400000
set_option maxRecDepth 6100
variable {t : Bool} {S : Tests} {G : Program} {D : Test}

structure Decomposition (t : Bool) (G : Program) (D : Test) (S : Tests) : Prop where
  colors : Colors G D S
  maximum : ∀ P, Colors G D P → P.length ≤ S.length
  free : Free (!t) (parts (!t) S)
  covers : (parts (!t) S).flatten.Perm (exposed (!t) D)
  count : S.length ≤ 8
  small : (exposed (!t) D).length < 64 → S.length ≤ 7
  localCost : ∀ f ∈ S, (inputs.filter f).length ≤ cost G f + 1
  inputsOnce : (S.map fun f => (inputs.filter f).length).sum = (inputs.filter D).length
  gatesOnce : (S.map (cost G)).sum = cost G D
  budget : (inputs.filter D).length + residual G S = cost G D + S.length
  tight : (inputs.filter D).length ≤ cost G D + (tightClasses G S).length

theorem decomposeTest (ok : Run t G) (a : Additive D) :
    ∃ S, Decomposition t G D S := by
  obtain ⟨S,v,h,l⟩ := finest ok a
  have o : Run (!(!t)) G := by simpa using ok
  obtain ⟨f,p⟩ := directFamily o v
  have j := seven f
  rw [p.length_eq] at j
  unfold parts at j
  rw [List.length_map] at j
  have b := localAccount ok a v l
  exact ⟨S,v,h,f,p,rangeColors ok v,j,l,inputSum v,costSum ok.1 v a,b.1,b.2⟩

/-- The residual counts are per class. Y counts gates with two even operands. -/
def price (t : Bool) (G : Program) (S : Tests) : Int :=
  (helpers t G).length + Y G + (residual G S : Int) - S.length

structure Interface (t : Bool) (G : Program) (S : Tests) : Prop where
  split : Decomposition t G oddMask S
  coreCover : (parts (!t) S).flatten.Perm (core (!t))
  joinCount : 32 + (residual G S : Int) = X G + S.length
  tightCount : 32 ≤ X G + (tightClasses G S).length
  equality : X G = 24 ↔ S.length = 8 ∧ residual G S = 0
  identity : (G.length : Int) = 64 + price t G S

theorem interfaceOf (ok : Run t G) (fr : Fresh G) : ∃ S, Interface t G S := by
  obtain ⟨S,u⟩ := decomposeTest ok odd_additive
  have c := u.covers
  rw [allMarked] at c
  have i := u.budget
  have h := u.tight
  rw [show (inputs.filter oddMask).length = 32 by native_decide] at i h
  have b := u.count
  have k := oddCost G
  have z := helpCount ok fr
  exact ⟨S,u,c,by omega,by omega,by omega,by unfold price;omega⟩

theorem forward (h : Computes G) (a : Additive D) :
    ∃ S, Decomposition false G D S := decomposeTest (asRun h) a

/-- This is an equivalence. Its right hand side still needs a proof. -/
theorem priceCriterion :
    MC.Optimal88 ↔ ∀ G S, Run false G → Fresh G → Interface false G S →
      24 ≤ price false G S := by
  constructor
  · intro ans G S ok _ u
    have hc : Computes G := ⟨ok.1,fun _ i => ok.2 (List.mem_append_right _ i)⟩
    have := ans.2 _ hc
    have := u.identity
    omega
  intro k
  refine ⟨upper88,?_⟩
  intro G h
  obtain ⟨F,_,_,_,v,l⟩ := simultaneous h
  have f := freshLeast v.forward v.minimum
  obtain ⟨S,u⟩ := interfaceOf v.forward f
  have := k _ _ v.forward f u
  have := u.identity
  omega

#print axioms MC.Pieces.forward
#print axioms MC.Pieces.interfaceOf
#print axioms MC.Pieces.priceCriterion
end MC.Pieces
