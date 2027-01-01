import PieceResponse
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse MC.Dual
set_option maxHeartbeats 4500000
set_option maxRecDepth 6500
variable {t : Bool} {U V : Word} {F T L : Program} {e a : Int} {B : Blocks}

theorem allMarked (t : Bool) : exposed t oddMask = core t := by cases t <;> native_decide

theorem filterOdd (U : Word) : ((U.filter oddMask).length : Int) = massO U := by
  induction U with
  | nil => rfl
  | cons x U ih =>
    rw [List.filter_cons,mass_cons,bit]
    cases h : oddMask x <;> simp [ih,Int.add_comm]

/-- The two responses are drawn from one and the same reversal history. -/
theorem both (s : Stable F T e a) :
    ∃ U V, Duality false F T U ∧ Duality true T F V ∧
    (mass true T oddMask : Int) = 2*X T ∧ (mass false F oddMask : Int) = 2*X F := by
  obtain ⟨U,V,k,_⟩ := s.history
  have f := freshLeast s.forward s.minimum
  have b := freshLeast s.dual (s.sameLength.symm ▸ s.minimum)
  have r := k.back
  rw [switchKey] at r
  have p : Duality false F T U :=
    ⟨s.forward,s.dual,f,b,s.backUse,k.front,fun x => (traceCount k x).2⟩
  have q : Duality true T F V :=
    ⟨s.dual,s.forward,b,f,s.frontUse,r,fun x => (traceCount k x).1⟩
  have i : mass true T oddMask = (U.filter oddMask).length := p.bill _
  have j : mass false F oddMask = (V.filter oddMask).length := q.bill _
  exact ⟨U,V,p,q,by rw [i,filterOdd,(counts k).1],by rw [j,filterOdd,(counts k).2]⟩

structure FullPartition (t : Bool) (F T : Program) (L : Program) (B : Blocks) : Prop where
  data : Response t F T oddMask L B
  boundary : Partition L (core t) B
  amount : (L.length : Int) = 2*X T
  expense : 24 ≤ X T
  forced : 32 ≤ X T + ((best B).length : Int)
  ceiling : (best B).length ≤ B.length ∧ B.length ≤ 8
  sharp : X T = 24 ↔ B.length = 8 ∧ ∀ p ∈ B, efficient p = true
  matchOdd : ∀ x, x ∈ core (!t) ∨ x ∈ helpers (!t) T ∨ 0 < Dual.weight (!t) T x →
    selected t B x = (oddMask x).toNat

theorem fullPartition (q : Duality t F T U) (z : (mass (!t) T oddMask : Int) = 2*X T) :
    ∃ L B, FullPartition t F T L B := by
  obtain ⟨L,B,r⟩ := response q odd_additive
  have d := r.estimate.split
  have h := r.compressed
  have y := r.equality
  rw [allMarked] at d h y
  rw [(flagTest t).2.1] at h y
  rw [← r.measure] at z
  have l : (best B).length ≤ B.length := List.length_filter_le _ _
  have k := r.count
  exact ⟨L,B,r,d,z,by omega,by omega,⟨l,k⟩,by rw [← y];omega,r.joint⟩

#print axioms MC.Pieces.fullPartition
end MC.Pieces
