import OneSideOnly
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
def ownResiduals (F : List Gate) (j : Nat) :=
  (F.filter (own j)).map (fun g => residual (val g))

theorem conflictIn (p : Valid F) (s : Triple.Pair i j)
    (w : Conflict F x y) (z : nib j x = 0) :
    nib 7 x ^^^ nib 7 y ∈ nibSums (ownResiduals F j) := by
  let T := ownResiduals F j
  have src (x) (m : x ∈ wires F) (u : act x) (z : nib j x = 0) : residual x ∈ nibSums T := by
    by_cases k : residual x = 0
    · rw [k];exact nibZero _
    obtain ⟨g,t,a,b,c⟩ := residualSource p m u k
    obtain ⟨mg,hg⟩ := List.mem_filter.mp t
    have e : nib j (val g) = 0 := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact b.trans z
      exact a.trans z
    have v : g ∈ F.filter (own j) :=
      List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨hg,beq_iff_eq.mpr e⟩⟩
    exact nibIncl (List.mem_map.mpr ⟨g,v,by simp [residual,a,b,c]⟩)
  have y0 : nib j y = 0 := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact w.three.symm.trans z
    exact w.zero.symm.trans z
  have r : nib 7 x ^^^ nib 7 y = residual x ^^^ residual y := by
    unfold residual
    rw [w.zero,w.three]
    bv_decide
  rw [r]
  exact nibAdd (src x w.left w.ax z) (src y w.right w.ay y0)

theorem ownResidualRank (p : Valid F) (d : (F.filter highOnly).length ≤ 5) (s : Triple.Pair i j)
    (all : ∀ x y, Conflict F x y → nib j x = 0)
    (V : List Nib) (cover : ownResiduals F j ⊆ nibSums V) : 3 ≤ V.length := by
  have h := conflictRank p (by omega) V (fun x y w =>
    nibClosure cover (conflictIn p s w (all x y w)))
  have := extra p
  omega

theorem tightDim (p : Valid F) (n : (F.filter Triple.helper).length ≤ 11)
    (s : Triple.Pair i j) (e : hasPair F j) (a : 3 ≤ (F.filter (own j)).length)
    (V : List Nib) (v : ∀ g ∈ M F i j, nib i (val g) ∈ nibSums V) :
    6 ≤ (F.filter (own j)).length + V.length := by
  obtain ⟨x,y,w,z⟩ := e
  obtain ⟨G,q⟩ := cutAt p n w
  have t := q.strict (ownTag j) (by rw [ownTagMem s];exact beq_iff_eq.mpr z)
  unfold tally at t
  rw [ownTagEq s] at t
  have b := ownLow q.valid s V (by
    intro g m
    obtain ⟨mg,u⟩ := List.mem_filter.mp m
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp u
    obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp l
    let C (a b : Nib) := decide ((a,b) = bothLow g)
    have mem : g ∈ G.filter (tagged 0 3 C) :=
      List.mem_filter.mpr ⟨mg,Bool.and_eq_true_iff.mpr ⟨h,decide_eq_true rfl⟩⟩
    have pos : 0 < tally F C := Nat.lt_of_lt_of_le (List.length_pos_of_mem mem) (q.mono C)
    obtain ⟨f,mf⟩ := List.exists_mem_of_length_pos pos
    obtain ⟨m',z'⟩ := List.mem_filter.mp mf
    obtain ⟨hf,zf⟩ := Bool.and_eq_true_iff.mp z'
    have e : bothLow f = bothLow g := of_decide_eq_true zf
    have e' : nib i (val f) = nib i (val g) ∧ nib j (val f) = nib j (val g) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact Prod.mk.inj e
      exact And.symm (Prod.mk.inj e)
    rw [←e'.1]
    exact v f (List.mem_filter.mpr ⟨m',Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨hf,by rw [e'.1];exact k⟩,by rw [e'.2];exact r⟩⟩))
  omega

structure Barrier (F : List Gate) (i j : Nat) : Prop where
  pair : Triple.Pair i j
  location : ∀ x y, Conflict F x y → nib j x = 0
  pure : 3 ≤ (F.filter (own j)).length ∧ (F.filter (own j)).length ≤ 4
  other : (F.filter (own i)).length ≤ 3
  mixed : 4 ≤ (M F i j).length ∧ (M F i j).length ≤ 8
  collisions : (M F 0 3).length ≤ (mixKeys F).length + 1
  residuals : ∀ V : List Nib, ownResiduals F j ⊆ nibSums V → 3 ≤ V.length
  exactDim : ∃ V : List Nib, (F.filter (own j)).length + V.length = 6 ∧
    (∀ x ∈ wires F, nib j x ≠ 0 → nib i x ∈ nibSums V) ∧
    ∀ W : List Nib, (∀ g ∈ M F i j, nib i (val g) ∈ nibSums W) → V.length ≤ W.length

theorem barrierOf (p : Valid F) (d : (F.filter highOnly).length ≤ 5)
    (n : (F.filter Triple.helper).length ≤ 11) (s : Triple.Pair i j)
    (all : ∀ x y, Conflict F x y → nib j x = 0) : Barrier F i j := by
  have a := ownResidualRank p d s all
  have lo := a _ (fun _ m => nibIncl m)
  rw [ownResiduals,List.length_map] at lo
  have hi := (oddOwn p (by omega) n s).1
  obtain ⟨x,y,w⟩ := conflictHi p (by omega)
  have e : hasPair F j := ⟨x,y,w,all _ _ w⟩
  have h := size F s
  have k := size F (i:=0) (j:=3) (.inl ⟨rfl,rfl⟩)
  have l := fourOddMixed p (by omega) n
  have m : 4 ≤ (M F i j).length := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> omega
  have other : (F.filter (own i)).length ≤ 3 := by
    obtain ⟨v,t⟩ := oddOwn p (by omega) n (i:=j) (j:=i) (s.symm.imp And.symm And.symm)
    apply Nat.le_of_not_gt
    intro bad
    have u := t (by omega) x y w
    have z := all x y w
    have b := w.ax
    unfold nib at u z
    unfold act stripe at b
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> bv_decide
  refine ⟨s,all,⟨lo,hi⟩,other,⟨m,by omega⟩,consumed p d n s e,a,?_⟩
  obtain ⟨V,c,v⟩ := ownDim p s
  have b := tightDim p n s e lo V (by
    intro g mg
    obtain ⟨z,f⟩ := List.mem_filter.mp mg
    exact v _ (tailVal (List.mem_map_of_mem z)) (bne_iff_ne.mp (Bool.and_eq_true_iff.mp f).2))
  refine ⟨V,by omega,v,?_⟩
  intro W cov
  have := tightDim p n s e lo W cov
  omega

theorem barrier11 (p : Valid F) (d : (F.filter highOnly).length ≤ 5)
    (n : (F.filter Triple.helper).length ≤ 11) :
    Barrier F 0 3 ∨ Barrier F 3 0 :=
  (oneSideOnly p d n).imp (barrierOf p d n (.inl ⟨rfl,rfl⟩))
    (barrierOf p d n (.inr ⟨rfl,rfl⟩))

#print axioms barrier11
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
