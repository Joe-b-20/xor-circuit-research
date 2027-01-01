import RelayBranches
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
variable {j1 j2 : Nat} {o : Spot}

theorem localPairCap (p : Valid F) (l : routedCost F ≤ 93) (a : r ∈ blocks) (b : s ∈ blocks)
    (n : r ≠ s) (x : CanSave F r j1) (y : CanSave F s j2) : j1 + j2 ≤ 5 := by
  let d := fun i => (if i = r then j1 else 0) + (if i = s then j2 else 0)
  have cap := Trail.aggregate p d (by
    intro i;by_cases h : i = r
    · subst i;simpa [d,n] using x
    by_cases k : i = s
    · subst i;simpa [d,h] using y
    simp [d,h,k];exact oldCredit p ⟨_,Flow.ordinary p _,Nat.zero_le _⟩)
  have calc1 (i m : Nat) (u : i ∈ blocks) :
      (blocks.map fun j => if j = i then m else 0).sum = m := by
    simp [blocks] at u
    rcases u with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [blocks]
  have add (L : List Nat) : (L.map d).sum = (L.map fun i => if i = r then j1 else 0).sum +
      (L.map fun i => if i = s then j2 else 0).sum := by
    induction L with
    | nil => rfl
    | cons i L ih => simp only [List.map_cons,List.sum_cons,ih];unfold d;omega
  rw [add,calc1 _ _ a,calc1 _ _ b] at cap;omega

def irregular (F : List Gate) (r : Nat) := ¬Single F (atBlock r) ∨ Forked F r

structure At93 (F : List Gate) (r s : Nat) : Prop where
  rs : r ≠ s
  left : r ∈ affected F
  right : s ∈ affected F
  cover : ∀ i ∈ affected F, i = r ∨ i = s
  simple : straight F r
  hard : irregular F s
  leftLimit : ∀ n, CanSave F r n → n ≤ 2
  rightLimit : ∀ n, CanSave F s n → n ≤ 3

theorem case93 (p : Valid F) (l : F.length ≤ 77) (v : routedCost F ≤ 93) :
    routedCost F = 93 ∧ (affected F).length = 2 ∧ (branchBlocks F).length = 1 ∧ ∃ r s, At93 F r s := by
  have z := minimumTwo p (by omega)
  have b := Trail.pressure p
  have e : (affected F).length = 2 := by omega
  have := mustBranch p l e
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

theorem At93.bound (q : At93 F r s) (p : Valid F) :
    Portals.due F s ≤ 3 ∧ (arrivals F s).length ≤ 3 ∧
      (2 ≤ (arrivals F s).length → ¬Isolates F s) := by
  have a := q.rightLimit _ (Portals.stronger p s)
  refine ⟨a,by unfold Portals.due bandCost at a;split at a <;> omega,?_⟩
  intro n u
  have := q.rightLimit _ (oldCredit p (Ripple.twoExtra u));omega

theorem At93.one (_q : At93 F r s) (p : Valid F) (e : arrivals F s = [a]) : Forked F s := by
  have m : a ∈ arrivals F s := by simp [e]
  obtain ⟨t,v⟩ := bitOf (arrival.mp m).2.2.2
  have k : entries F s t ⊆ [a] := by rw [←e];exact fun _ u => (fromEntry p u).1
  have n : (entries F s t).length ≤ [a].length := subLen (((slotsDistinct p).filter _).filter _) k
  have y := List.length_pos_of_mem (intoEntry p m v)
  rw [List.length_cons,List.length_nil] at n
  obtain ⟨c,_,u,_,l⟩ := oneFork p (r:=s) (t:=t) (by omega)
  exact ⟨c.t,tip c,l,u⟩

end
end MC.Cut.Strip.Fold
