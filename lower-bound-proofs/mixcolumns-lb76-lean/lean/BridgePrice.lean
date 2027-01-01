import OneCone
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}

def bridges (F : List Gate) (B : Nat → Bool) :=
  (F.filter (across F whole B)).length

theorem splitAll (p : Least F) (B : Nat → Bool) :
    Routes.repeats F = forced F B + forced F (complement B) + bridges F B := by
  have s (C : Nat → Bool) : side whole C = C := by funext i; simp [side,whole]
  rw [←forceAll p,crossCount p.valid whole B,s,s]
  rfl

theorem coupledOfBridge (h : 0 < bridges F B) : coupled F B := by
  obtain ⟨g,u⟩ := List.exists_mem_of_length_pos h
  obtain ⟨m,a⟩ := List.mem_filter.mp u
  obtain ⟨n,⟨i,t,v,y⟩,⟨j,s,w,z⟩⟩ := acrossIff.mp a
  have ne : block j ≠ block i := by intro e;simp [complement,e,v] at w
  exact ⟨block i,blockMem t,v,block j,blockMem s,ne,g,
    List.mem_filter.mpr ⟨m,decide_eq_true ⟨n,i,t,by simp,y⟩⟩,
    List.mem_filter.mpr ⟨m,decide_eq_true ⟨n,j,s,by simp,z⟩⟩⟩

/-- Every cut pays for its selected block savings. Any genuine connection
    across the cut forces one additional unit, even if it crosses many times. -/
theorem bridgePrice (p : Least F) (B : Nat → Bool) {d : Rate}
    (q : ∀ r ∈ blocks, amountIn r (Routes.size F) = d r + amountIn r (Bundle.size P))
    (v : Bundle.Valid P) (e : P.root = F)
    (y : routedCost F = Bundle.totalCost P + (blocks.map d).sum) :
    regional B d + (if 0 < bridges F B then 1 else 0) ≤ forced F B + bridges F B := by
  have u := splitAll p B
  have a := Routes.balance F
  rw [allUsed p] at a
  have z : regional B d + regional (complement B) d = (blocks.map d).sum := regionalSplit _ _
  split
  next h =>
    have c : coupled F (complement (complement B)) := by
      rw [show complement (complement B) = B by funext i;simp [complement]]
      exact coupledOfBridge h
    have := sharpForced p _ q v e c
    omega
  have := upperForced ⟨p.valid.ok,p.shortest⟩ (complement B) q v e
  omega

def singleBlock (r : Nat) (i : Nat) := i == r

theorem noInternalRepeat (p : Valid F) (s : r ∈ [2,5,6,7]) :
    forced F (singleBlock r) = 0 := by
  rw [forcedFormula p]
  apply zeros
  intro j m
  obtain ⟨g,_,rfl⟩ := List.mem_map.mp m
  apply Nat.sub_eq_zero_of_le
  have t : ∀ i ∈ positions, ∀ r ∈ [2,5,6,7], block i = r → i = r := by native_decide
  apply subLen (ys:=[r]) (((show positions.Nodup by decide).filter _).filter _)
  intro i v
  obtain ⟨u,w⟩ := List.mem_filter.mp v
  exact List.mem_singleton.mpr (t i (List.mem_filter.mp u).1 r s (beq_iff_eq.mp w))

theorem singletonPrice (p : Least F) (m : r ∈ affected F) (s : r ∈ [2,5,6,7]) (n : Nat)
    (save : CanSave F r n) : n + 1 ≤ bridges F (singleBlock r) := by
  obtain ⟨d,P,h,e,v,y,_,q⟩ := regionMinimum p.valid
  have u := bridgePrice p (singleBlock r) q v e y
  have a := (h r).2 n save
  have z : blocks.filter (singleBlock r) = [r] :=
    (show ∀ i ∈ [2,5,6,7], blocks.filter (singleBlock i) = [i] by native_decide) r s
  have k : 2 ≤ bridges F (singleBlock r) := twoPhysical p m s
  rw [noInternalRepeat p.valid s,if_pos (by omega),regional,z] at u
  simp at u;omega

theorem threePhysical (p : Least F) (m : r ∈ affected F) (s : r ∈ [2,5,6,7]) :
    3 ≤ bridges F (singleBlock r) ∧
    (r ∈ branchBlocks F → 4 ≤ bridges F (singleBlock r)) := by
  have a := singletonPrice p m s _ (floorIn p.valid r)
  have t := of_decide_eq_true (List.mem_filter.mp m).2
  rw [guaranteed,if_pos t] at a
  constructor
  · split at a <;> omega
  intro v
  rw [if_pos (of_decide_eq_true (List.mem_filter.mp v).2)] at a
  exact a
#print axioms threePhysical
end
end MC.Cut.Strip.Fold.Triad.Core
