import ArchSingle
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
/-- An exact restriction for a shared import of unrestricted multiplicity. -/
def Sole79 (F : List Gate) (T : Mask) :=
  F.length = 79 ∧ ¬dot 15 (nib 7 T) ∧ (chargedArms F T).length = 2 ∧
  (∀ i ∈ affected F, i = 2 ∨ i = 6) ∧ (affected F).length = 2 ∧
  Forked F 2 ∧ Forked F 6 ∧ 94 ≤ routedCost F ∧
  ∃ g h, arrivals F 2 = [(2,g)] ∧ arrivals F 6 = [(6,h)] ∧ g ≠ h

theorem sole (q : Global F t T) (l : F.length ≤ 79) : t = 7 ∧ Sole79 F T := by
  have v := linePrice q
  by_cases ht : t = 7
  case neg => have := q.ordinary ht;omega
  subst t
  obtain ⟨ρ,e⟩ := editExists q.good
  obtain ⟨⟨j,u,g,a⟩,h,b⟩ := bothVisible q l e
  have sj : j ∈ positions := by rcases u with rfl|rfl <;> decide
  have sk : 7 ∈ positions := by decide
  have ne : g ≠ h := by
    intro eq;subst h
    exact a.2.2 (q.blind (by decide) a.1 b.1 sj a.2.1)
  have k := (twoOnly q l (seenArm q a.1) (seenArm q b.1) ne).1
  have d : arrivals F 2 = [(2,g)] := justOne q l sj sk a b (by decide)
  have f : arrivals F 6 = [(6,h)] := justOne q l sk sj b a (by decide)
  have x := singletonFork q.good d
  have y := singletonFork q.good f
  have cov (i) (m : i ∈ affected F) : i = 2 ∨ i = 6 := by
    obtain ⟨_,z⟩ := entryAt q.good m
    exact allSeen q l sj sk a b ne z
  have al : (affected F).length ≤ 2 := subLen
    (show (affected F).Nodup from (show blocks.Nodup by decide).filter _)
    (show affected F ⊆ [2,6] by intro i m;simpa using cov i m)
  have m2 : 2 ∈ affected F := affectedOf q.good a.1
  have m6 : 6 ∈ affected F := affectedOf q.good b.1
  have b2 : 2 ∈ branchBlocks F := List.mem_filter.mpr ⟨m2,decide_eq_true (.inr x)⟩
  have b6 : 6 ∈ branchBlocks F := List.mem_filter.mpr ⟨m6,decide_eq_true (.inr y)⟩
  have bl : 2 ≤ (branchBlocks F).length := subLen (show [2,6].Nodup by decide)
    (show [2,6] ⊆ branchBlocks F by simp [b2,b6])
  have y1 := minimumTwo q.good l
  have y2 := Trail.pressure q.good
  rw [price,if_pos rfl] at v
  split at v
  · omega
  next n => exact ⟨rfl,by omega,n,k,cov,by omega,x,y,by omega,g,h,d,f,ne⟩

theorem sole80 (q : Global F t T) (n : 2 ≤ (arrivals F r).length) : 80 ≤ F.length := by
  apply Nat.le_of_not_gt;intro h
  obtain ⟨_,_,_,_,cov,_,_,_,_,g,u,v,y,_⟩ := sole q (by omega)
  obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by omega)
  rcases cov r (affectedOf q.good m) with rfl|rfl <;> simp [v,y] at n

theorem noPair79 (p : Valid F) (l : F.length ≤ 79) (k : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : Band F r t X) (c : Uniform F s w Y) : X ≠ Y := by
  intro eq
  have q : Global F t X := by
    refine ⟨p,b.st,b.pos,b.lane,b.ne,?_⟩
    intro i _ m
    rcases k i (affectedOf p m) with h|h
    · rw [h] at m;exact b.imports _ m
    rw [h] at m;exact (c.imports _ m).trans eq.symm
  have := sole80 q (Nat.le_of_eq b.count.symm)
  omega
end Bridge

end
end MC.Cut.Strip.Fold
