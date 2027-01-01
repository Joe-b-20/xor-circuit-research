import ArchRanks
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
theorem rich93 (p : Valid F) (l : F.length ≤ 79) (rich : Rich F) (v : routedCost F ≤ 93) :
    routedCost F = 93 ∧ (affected F).length = 2 ∧ (branchBlocks F).length = 1 ∧ ∃ r s, At93 F r s := by
  have z := minimumTwo p (by omega)
  have b := Trail.pressure p
  have e : (affected F).length = 2 := by omega
  have := branch80 p rich l e
  have n : (branchBlocks F).length = 1 := by omega
  refine ⟨by omega,e,n,?_⟩
  have eq : ∃ s, branchBlocks F = [s] := by
    match h : branchBlocks F with
    | [] => simp [h] at n
    | [s] => exact ⟨s,rfl⟩
    | _::_::_ => simp [h] at n
  obtain ⟨s,es⟩ := eq
  have m : s ∈ branchBlocks F := by simp [es]
  obtain ⟨y,d⟩ := List.mem_filter.mp m
  have law : ¬Single F (atBlock s) ∨ Forked F s := of_decide_eq_true d
  have pick : ∃ r ∈ affected F, r ≠ s ∧ ∀ i ∈ affected F, i = r ∨ i = s := by
    have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
    match h : affected F with
    | [] => simp [h] at e
    | [_] => simp [h] at e
    | [i,j] =>
      simp [h] at nd y
      rcases y with rfl|rfl
      · exact ⟨j,by simp,Ne.symm nd,by simp [or_comm]⟩
      exact ⟨i,by simp,nd,by simp⟩
    | _::_::_::_ => simp [h] at e
  obtain ⟨r,x,ne,k⟩ := pick
  have plain : ¬(¬Single F (atBlock r) ∨ Forked F r) := by
    intro u
    have m : r ∈ branchBlocks F := List.mem_filter.mpr ⟨x,decide_eq_true u⟩
    exact ne (by simpa [es] using m)
  have a : CanSave F r 2 := by
    have t := floorIn p r
    rwa [guaranteed,if_pos (of_decide_eq_true (List.mem_filter.mp x).2),if_neg plain] at t
  have b : CanSave F s 3 := by
    have t := floorIn p s
    rwa [guaranteed,if_pos (of_decide_eq_true (List.mem_filter.mp y).2),if_pos law] at t
  have u := (List.mem_filter.mp x).1;have w := (List.mem_filter.mp y).1
  refine ⟨r,s,ne,x,y,k,straightOf p r plain,law,?_,?_⟩
  · intro i t;have := localPairCap p v u w ne t b;omega
  intro i t;have := localPairCap p v u w ne a t;omega



def DoubleEntry (F : List Gate) (s : Nat) :=
  ∃ a, arrivals F s = [a] ∧ Forked F s ∧ signal F a = val a.2 ∧
    a.2.1 ∈ stage F ∧ a.2.2 ∈ stage F ∧ seeAt a.1 (val a.2) = 0 ∧ ¬dropHigh a.1

def Triangle (F : List Gate) (s : Nat) :=
  (∀ a ∈ arrivals F s, signal F a ∈ stage F) ∧ (∃ w ∈ positions, Ripple.InStripe F s w) ∧
    ¬Forked F s ∧ ∃ a d o, arrivals F s = [a,d,o] ∧ signal F a ^^^ signal F d ^^^ signal F o = 0

def LastOnly (F : List Gate) (s t : Nat) (X : Mask) :=
  ∃ Y, Uniform F s 7 Y ∧ X ≠ Y ∧ Forked F s ∧
    1 ≤ (arrivals F s).length ∧ (arrivals F s).length ≤ 3 ∧
    (t ≠ 7 → ¬dot 15 (nib 7 Y) ∧ 74 + (chargedArms F Y).length ≤ F.length)

def AtEdge (F : List Gate) (r s : Nat) :=
  At93 F r s ∧ ∃ t X, Band F r t X ∧ ¬Forked F r ∧
    (DoubleEntry F s ∨ Triangle F s ∨ LastOnly F s t X)

theorem edge (q : At93 F r s) (p : Valid F) (l : F.length ≤ 78) (rich : Rich F) :
    AtEdge F r s := by
  obtain ⟨t,X,b,nf,y⟩ := q.edge p l
  refine ⟨q,t,X,b,nf,?_⟩
  have lastOne (w Y) (c : Uniform F s w Y) (fk : Forked F s) (m : 1 ≤ (arrivals F s).length) :
      LastOnly F s t X := by
    have z := limitsOf p (by omega) rich q.cover b c nf
    obtain ⟨rfl,y⟩ := forceLast p (by omega) c z (.inr ⟨l,m⟩)
    exact ⟨_,c,noPair79 p (by omega) q.cover b c,fk,m,(q.bound p).2.1,
      fun a => ⟨y a,(z.2.1 a rfl).1⟩⟩
  rcases y with ⟨j,fk⟩|⟨Y,c,fk⟩|⟨n,st,⟨w,h,ins⟩,v⟩
  · obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F s).length by omega)
    have g : arrivals F s = [a] := by
      obtain ⟨b,k⟩ := List.length_eq_one_iff.mp j;simpa [k] using (by rw [k] at m;rw [←List.mem_singleton.mp m] : [b] = [a])
    by_cases st : signal F a ∈ stage F
    · have z : signal F a ≠ 0 := (arrival.mp m).2.2.2
      obtain ⟨w,u,v⟩ := laneStage p st z
      exact .inr (.inr (lastOne w _ ⟨u,v,st,z,by simp [g]⟩ fk (by omega)))
    exact .inl ⟨a,g,fk,importedValue p m st⟩
  · exact .inr (.inr (lastOne 7 Y ⟨c.pos,c.lane,c.st,c.ne,c.imports⟩ fk (by rw [c.count];decide)))
  rcases v with ⟨fk,Y,d⟩|v
  · obtain ⟨a,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F s).length by omega)
    have e := d a m
    have z : signal F a ≠ 0 := (arrival.mp m).2.2.2
    have c : Uniform F s w Y := ⟨h,e ▸ ins a m,e ▸ st a m,e ▸ z,d⟩
    exact .inr (.inr (lastOne w _ c fk (by omega)))
  exact .inr (.inl ⟨st,⟨w,h,ins⟩,v⟩)

theorem boundary93 (p : Valid F) (l : F.length ≤ 78) (v : routedCost F ≤ 93) :
    routedCost F = 93 ∧ Rich F ∧ (affected F).length = 2 ∧ (branchBlocks F).length = 1 ∧
    ∃ r s, AtEdge F r s := by
  obtain ⟨a,b,c,r,s,q⟩ := limit93 p l v
  have h := richOf p (by omega)
  exact ⟨a,h,b,c,r,s,edge q p l h⟩
end Bridge

end
end MC.Cut.Strip.Fold
