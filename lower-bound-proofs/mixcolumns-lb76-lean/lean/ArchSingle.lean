import ArchSeen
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
theorem bothVisible (q : Global F 7 T) (l : F.length ≤ 79) (e : Edit F ρ) :
    (∃ j, (j = 1 ∨ j = 3) ∧ ∃ g, Seen F T j 2 g) ∧ ∃ h, Seen F T 7 6 h := by
  have v (j) (s : j ∈ positions) (n : j ≠ 1) (m : j ≠ 3) (k : j ≠ 4) (d : j ≠ 7) :
      damages ρ j = 0 := by
    apply Classical.byContradiction;intro h
    obtain ⟨_,_,a⟩ := sourceOf q e s h
    have := places q s a;omega
  have u := damageLine q e
  unfold Ripple.changed at u
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at u
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at u
  have a := v 0 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := v 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have c := v 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have d := v 6 (by decide) (by decide) (by decide) (by decide) (by decide)
  have y := exclusive q l e
  have u1 := wrongSize ρ (by decide : 1 ∈ positions)
  have u3 := wrongSize ρ (by decide : 3 ∈ positions)
  have u4 := wrongSize ρ (by decide : 4 ∈ positions)
  have u7 := wrongSize ρ (by decide : 7 ∈ positions)
  obtain ⟨i,h,m⟩ := sourceOf q e (by decide : 7 ∈ positions) (by omega)
  have z := places q (by decide) m
  have hi : i = 6 := by omega
  subst i
  refine ⟨?_,h,m⟩
  by_cases t : damages ρ 1 = 0
  · obtain ⟨i,g,v⟩ := sourceOf q e (by decide : 3 ∈ positions) (by omega)
    have := places q (by decide) v
    have hi : i = 2 := by omega
    exact ⟨3,.inr rfl,g,hi ▸ v⟩
  obtain ⟨i,g,v⟩ := sourceOf q e (by decide : 1 ∈ positions) t
  have := places q (by decide) v
  have hi : i = 2 := by omega
  exact ⟨1,.inl rfl,g,hi ▸ v⟩

theorem justOne (q : Global F 7 T) (l : F.length ≤ 79) (sj : j ∈ positions) (sk : t ∈ positions)
    (a : Seen F T j i g) (b : Seen F T t w h) (z : block i ≠ block w) :
    arrivals F (block i) = [(i,g)] := by
  have ne : g ≠ h := by
    intro eq;subst h
    exact a.2.2 (q.blind z a.1 b.1 sj a.2.1)
  have line : Ripple.InStripe F (block i) 7 := fun d m => by rw [q.imports _ _ m];exact q.lane
  have k : arrivals F (block i) ⊆ [(i,g)] := by
    rintro ⟨y,u⟩ m
    rcases (twoOnly q l (seenArm q a.1) (seenArm q b.1) ne).2 _ (seenArm q m) with v|v
    · exact List.mem_singleton.mpr (Ripple.noDuplicate q.good q.pos line m a.1 v)
    change u = h at v;subst u
    exact (b.2.2 (q.blind z m b.1 sk b.2.1)).elim
  have u := subLen (show (arrivals F (block i)).Nodup from (slotsDistinct q.good).filter _) k
  have m := a.1
  match e : arrivals F (block i) with
  | [] => simp [e] at m
  | [v] => rw [e] at m;rw [←List.mem_singleton.mp m]
  | _::_::_ => simp [e] at u
theorem singletonFork (p : Valid F) (e : arrivals F s = [a]) : Forked F s := by
  have m : a ∈ arrivals F s := by simp [e]
  obtain ⟨t,v⟩ := bitOf (arrival.mp m).2.2.2
  have k : entries F s t ⊆ [a] := by rw [←e];exact fun _ u => (fromEntry p u).1
  have n : (entries F s t).length ≤ [a].length := subLen (((slotsDistinct p).filter _).filter _) k
  have y := List.length_pos_of_mem (intoEntry p m v)
  rw [List.length_cons,List.length_nil] at n
  obtain ⟨c,_,u,_,l⟩ := oneFork p (r:=s) (t:=t) (by omega)
  exact ⟨c.t,tip c,l,u⟩
end Bridge

end
end MC.Cut.Strip.Fold
