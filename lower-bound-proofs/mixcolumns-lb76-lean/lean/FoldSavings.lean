import FoldPrice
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

open Classical

theorem Line.arrivalFree (q : Line F r t T) (m : a ∈ arrivals F r) :
    spare F t T a.2 := by
  obtain ⟨_,u,_,_⟩ := arrival.mp m
  apply decide_eq_true;refine ⟨nonstage u,?_⟩
  by_cases z : val a.2 = 0
  · exact .inl z
  refine .inr (.inl ⟨?_,?_⟩)
  · intro h
    have d := q.profile.arrivalDark m
    have k := q.separate (tailVal (List.mem_map_of_mem (arrival.mp m).1)) (nonstage u)
      z h (List.mem_filter.mp u).1 (used u)
    rw [k,h.1,q.edge h.1] at d;contradiction
  have e := q.imports a m
  have y := q.st;rw [←e] at y
  rcases singleRaw q.good m y with ⟨l,h⟩|⟨l,h⟩
  · exact .inr (by simpa [Portals.signal,Flow.incoming,l,h] using e)
  exact .inl (by simpa [Portals.signal,Flow.incoming,l,h] using e)

theorem Line.savings (q : Line F r t T) :
    (arrivals F r).length + Routes.absent F ≤ (F.filter (spare F t T)).length := by
  let chargedSpare := fun g => spare F t T g && decide (0 < weightAt F g)
  have k : (arrivals F r).length ≤ (F.filter chargedSpare).length := by
    have v : Ripple.InStripe F r t := fun a m => by rw [q.imports _ m];exact q.lane
    have nd : ((arrivals F r).map Prod.snd).Nodup := injMapND ((slotsDistinct q.good).filter _)
      (fun _ m _ n h => Ripple.noDuplicate q.good q.pos v m n h)
    rw [←List.length_map (f:=Prod.snd) (as:=arrivals F r)]
    apply subLen nd
    intro g h
    obtain ⟨a,m,rfl⟩ := List.mem_map.mp h
    obtain ⟨y,u,_⟩ := arrival.mp m
    have y1 := List.length_pos_of_mem u
    exact List.mem_filter.mpr ⟨y,Bool.and_eq_true_iff.mpr
      ⟨q.arrivalFree m,decide_eq_true (by unfold weightAt;omega)⟩⟩
  have bound (G : List Gate) : (G.filter chargedSpare).length +
      (G.map fun g => 1 - weightAt F g).sum ≤ (G.filter (spare F t T)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      rw [List.filter_cons,List.map_cons,List.sum_cons,List.filter_cons]
      by_cases z : 0 < weightAt F g
      · rw [show chargedSpare g = spare F t T g from by simp [chargedSpare,z]]
        split <;> try rw [List.length_cons,List.length_cons]
        all_goals omega
      have a : val g ∉ stage F := by
        intro n;unfold weightAt retained at z;rw [if_pos n] at z;omega
      have b : spare F t T g := by
        apply decide_eq_true;refine ⟨a,.inr (.inr ?_)⟩
        rintro ⟨i,s,u⟩
        have := List.length_pos_of_mem (charged s u a)
        unfold weightAt at z;omega
      rw [if_pos b,List.length_cons,if_neg (fun h => z (of_decide_eq_true
        (Bool.and_eq_true_iff.mp h).2))];omega
  exact Nat.le_trans (Nat.add_le_add_right k _) (bound F)

/-- No bound on routed cost, path length, branching, or depth. -/
theorem Line.bound (q : Line F r t T) :
    88 + (arrivals F r).length + Routes.absent F ≤
      F.length + limitCost (t == 7) (nib t T) := by
  have := q.cheap;have := q.savings;omega

end
end MC.Cut.Strip.Fold
