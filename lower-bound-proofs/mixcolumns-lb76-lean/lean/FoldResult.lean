import FoldBook
import FoldEnd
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

/-- At equality all nonstage gates that read T outside group 7
must be the two arrival gates themselves. -/
theorem reads (q : Line F 2 7 T) (l : F.length = 80) (e : (arrivals F 2).length = 2)
    (m : g ∈ F) (n : val g ∉ stage F) (s : i ∈ positions) (v : i ≠ 7)
    (u : usedAt F i (val g)) (d : g.1 = T ∨ g.2 = T) :
    (2,g) ∈ arrivals F 2 := by
  have y : (F.filter (spare F 7 T)).length ≤ 2 := by
    have z := q.cheap
    simp only [limitCost,show (7 == 7) = true by decide,↓reduceIte] at z
    split at z <;> omega
  have a : g ∈ F.filter (spare F 7 T) := by
    refine List.mem_filter.mpr ⟨m,decide_eq_true ⟨n,?_⟩⟩
    by_cases z : val g = 0
    · exact .inl z
    exact .inr (.inl ⟨fun h => v (q.separate (tailVal (List.mem_map_of_mem m)) n z h s u),d⟩)
  have k : Ripple.InStripe F 2 7 := fun a m => by rw [q.imports _ m];exact q.lane
  have nd : ((arrivals F 2).map Prod.snd).Nodup := injMapND ((slotsDistinct q.good).filter _)
      (fun _ m _ n h => Ripple.noDuplicate q.good q.pos k m n h)
  have sub : (arrivals F 2).map Prod.snd ⊆ F.filter (spare F 7 T) := by
    intro h w
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp w
    exact List.mem_filter.mpr ⟨(arrival.mp m).1,q.arrivalFree m⟩
  have h : g ∈ (arrivals F 2).map Prod.snd := by
    apply Classical.byContradiction;intro z
    have t := subLen (List.nodup_cons.mpr ⟨z,nd⟩) (List.cons_subset.mpr ⟨a,sub⟩)
    rw [List.length_cons,List.length_map] at t;omega
  obtain ⟨⟨j,b⟩,t,rfl⟩ := List.mem_map.mp h
  have table : ∀ j ∈ positions, block j = 2 → j = 2 := by native_decide
  have a := arrival.mp t
  obtain rfl := table j (List.mem_filter.mp a.2.1).1 a.2.2.1
  exact t

structure Edge80 (F : List Gate) : Prop where
  cost : routedCost F = 91
  count : repeats F = 11
  absent : Routes.absent F = 0
  block2 : affected F = [2]
  branch : Forked F 2
  two : (arrivals F 2).length = 2
  stock : ∃ T, Line F 2 7 T ∧ T ∈ stage F ∧ stripe 7 ∈ stage F ∧ T ^^^ stripe 7 ∉ stage F ∧
    (∃ k ∈ List.range 4, rotate 3 k = nib 7 T ∧ renumber (book F 7) k ∈ choices) ∧
    (∀ g ∈ F, val g ∉ stage F → ∀ i ∈ positions, i ≠ 7 → usedAt F i (val g) →
      g.1 = T ∨ g.2 = T → (2,g) ∈ arrivals F 2)

theorem edge80 (p : Valid F) (v : routedCost F ≤ 91) (l : F.length = 80) : Edge80 F := by
  obtain ⟨u,r,h,b,z,_⟩ := small91 p v (by omega)
  obtain ⟨rfl,c⟩ := z l
  obtain ⟨T,t,w,y,k,d⟩ := restrict p c
  obtain ⟨_,_,_,_,e,_,_,n⟩ := c
  have := Routes.balance F
  exact ⟨u,by omega,n,h,b,e,T,t,w,y,k,d,
    fun _ m n _ s i a y => reads t l e m n s i a y⟩

theorem below80 (p : Valid F) (l : F.length ≤ 79) :
    92 ≤ routedCost F ∧ 13 + Routes.absent F ≤ repeats F := by
  have k : 92 ≤ routedCost F := Nat.le_of_not_gt fun h => by
    have := floor80 p (by omega);omega
  have := Routes.balance F;omega

/-- All restrictions are on the same potential counterexample. -/
structure Obstruction (F : List Gate) : Prop where
  old : Replay.Obstruction F
  split : F.length ≤ 77 → routedCost F ≤ 92 → routedCost F = 92 ∧ SevenSplit F
  small : F.length ≤ 79 → 92 ≤ routedCost F ∧ 13 + Routes.absent F ≤ repeats F
  next : routedCost F ≤ 91 → 80 ≤ F.length ∧ repeats F ≤ 11 ∧
    (F.length = 80 → Edge80 F) ∧
    (F.length ≤ 81 → routedCost F = 91 ∧ ∃ r, affected F = [r] ∧ Forked F r ∧
      ((arrivals F r).length = 1 ∨
        r = 2 ∧ ∃ T ∈ stage F, ∀ k ∈ arrivals F r, signal F k = T))
  prices : ∀ r t T, Line F r t T → 88 + (F.filter (spare F t T)).length ≤
    F.length + limitCost (t == 7) (nib t T)
  endCost : ∀ r t W, Net F r t W → ¬Forked F r → ∀ P, Build F P →
    targets F r t ⊆ top P → 88 + kept F ≤ F.length + Bundle.totalCost P

theorem strengthen (o : Replay.Obstruction F) : Obstruction F := by
  have a := o.old.base.base.old
  have p := a.old.1.old.old.valid
  have n := a.noneMissing
  refine ⟨o,final92 p,below80 p,?_,fun _ _ _ q => q.cheap,?_⟩
  · intro v
    have := Routes.balance F
    have l := floor80 p v
    refine ⟨l,by omega,edge80 p v,?_⟩
    intro w
    obtain ⟨y,r,z,e,_,d⟩ := small91 p v w
    exact ⟨y,r,z,e,d⟩
  intro r t W q e P b z
  have k : kept F ≤ Bundle.totalCost P := by
    have h := q.price (i:=0) e b z
    by_cases m : kept F ≤ Bundle.totalCost P
    · exact m
    have y := a.old.1.old.old.high
    have := h (by omega);omega
  have := q.price (i:=Bundle.totalCost P - kept F) e b z (by omega)
  omega

theorem reduction88 (h : Computes G) (l : G.length ≤ 87) :
    ∃ F, F.length ≤ G.length ∧ Obstruction F := by
  obtain ⟨F,w,y⟩ := Replay.reduction88 h l
  exact ⟨F,w,strengthen y⟩

theorem optimalIff88 : MC.Optimal88 ↔ ¬∃ F, Obstruction F := by
  constructor
  · rintro h ⟨F,y⟩
    exact Replay.optimalIff88.mp h ⟨F,y.old⟩
  intro n
  refine ⟨MC.upper88,?_⟩
  intro G h
  apply Nat.le_of_not_gt;intro v
  obtain ⟨F,_,w⟩ := reduction88 h (by omega)
  exact n ⟨F,w⟩

end
end MC.Cut.Strip.Fold
