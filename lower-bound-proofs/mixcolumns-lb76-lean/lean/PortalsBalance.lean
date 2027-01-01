import PortalsFour
import PortalsSharp
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}

variable {e : Spot} {B z w : Mask}

def oneOf (x y z w k : Mask) := k = x ∨ k = y ∨ k = z ∨ k = w

theorem inTriangle (a : x ≠ 0) (b : y ≠ 0) (c : z ≠ 0) (d : w ≠ 0)
    (h : twice (x ^^^ y ^^^ z ^^^ w) x y z w)
    (u : oneOf x y z w A) (v : oneOf x y z w B) (f : A ≠ B) :
    oneOf x y z w (A ^^^ B) ∧ plane A B x ∧ plane A B y ∧ plane A B z ∧ plane A B w := by
  unfold oneOf plane Portals.twice at *
  bv_decide

theorem singleFour (p : Valid F) (v : routedCost F ≤ 92) (z : affected F = [r])
    (n : F.length ≤ 77) (l : arrivals F r = [a,b',d,e]) :
    (∀ k ∈ arrivals F r, signal F k ∈ stage F) ∧
    signal F a ^^^ signal F b' ^^^ signal F d ^^^ signal F e = 0 := by
  have w := dueHere p (firstArrival p z).1
  have len : (arrivals F r).length = 4 := by simp [l]
  have k := fun a (m : a ∈ arrivals F r) => fullStage p (by omega : due F r ≤ (arrivals F r).length) m
  refine ⟨k,?_⟩
  have y : ¬Isolates F r := by
    intro h
    unfold due bandCost at w;rw [if_pos h] at w;omega
  rcases fourLaw p y l with t|t
  · exact t
  have nz (u) (m : u ∈ arrivals F r) : signal F u ≠ 0 := (arrival.mp m).2.2.2
  have one (u) (m : u ∈ arrivals F r) :
      oneOf (signal F a) (signal F b') (signal F d) (signal F e) (signal F u) := by
    simp [l] at m;unfold oneOf;grind
  obtain ⟨j,m,j',m',neq,h⟩ := (escape p n).2.2.2.2 _ z
  obtain ⟨o,t1,t2,t3,t4⟩ := inTriangle (nz a (by simp [l])) (nz b' (by simp [l]))
    (nz d (by simp [l])) (nz e (by simp [l])) t (one _ m) (one _ m') neq
  rcases h with h|h|h|⟨g,b,h⟩
  · exact (h (k j m)).elim
  · exact (h (k j' m')).elim
  · exfalso;apply h
    rcases o with o|o|o|o <;> rw [o] <;> apply k <;> simp [l]
  exfalso;apply h
  simp [l] at b;rcases b with rfl|rfl|rfl|rfl <;> assumption

theorem saturated (p : Valid F) (v : routedCost F ≤ 88 + 2 * (affected F).length)
    (m : r ∈ affected F) :
    Corridor F r ∧ (arrivals F r).length = 2 ∧
      ∃ T ∈ stage F, T ≠ 0 ∧ ∀ a ∈ arrivals F r, signal F a = T := by
  have k : (branchBlocks F).length = 0 := by have := pressure p;omega
  have y : ¬(¬Single F (atBlock r) ∨ Forked F r) := by
    intro h
    have e : r ∈ branchBlocks F := List.mem_filter.mpr ⟨m,decide_eq_true h⟩
    have := List.length_pos_of_mem e;omega
  have f : ¬Forked F r := fun t => y (.inr t)
  obtain ⟨T,i,h,j,g,q⟩ := Classical.byContradiction (p:=Single F (atBlock r)) (fun l => y (.inl l))
  obtain ⟨d,z⟩ := singleExit p q f
  have eq (a) (u : a ∈ arrivals F r) : signal F a = T := by
    obtain ⟨l,b,c,n⟩ := arrival.mp u
    obtain ⟨t,w⟩ := bitOf n
    exact imported p q (a:=a) c ((portBit p l b).mp w)
  refine ⟨⟨T,i,h,j,g,d,q,f,z,fun _ _ => runsToExit p z⟩,?_,T,q.base,q.nz,eq⟩
  obtain ⟨t,w⟩ := bitOf q.nz
  rw [←twoImports p q w]
  apply Nat.le_antisymm
  · apply subLen ((slotsDistinct p).filter _)
    intro a u;exact intoEntry p u (by rw [eq a u];exact w)
  apply subLen (((slotsDistinct p).filter _).filter _)
  exact fun _ u => (fromEntry p u).1

end
end MC.Cut.Strip.Portals
