import ExitPressure
import Shear
import GateFront
namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Back Back.Edge
open Zones (feeds)
set_option maxHeartbeats 4500000
variable {F : Plan}

theorem paidBoundary (p : Valid F) (u : totalCost F ≤ 89)
    (a : Joint.paid F.root 1 + Joint.paid F.root 2 +
        (if Joint.paid F.root 4 = 0 then 0 else 1) ≤ 2) :
    Joint.paid F.root 1 + Joint.paid F.root 2 +
        (if Joint.paid F.root 4 = 0 then 0 else 1) = 2 ∧
      Joint.paid F.root 1 ≤ 1 ∧ Joint.paid F.root 2 ≤ 1 ∧
      blockCost F 0 = 21 ∧ blockCost F 2 + Joint.paid F.root 1 = 12 ∧
      feeds (W F 7) := by
  have x : gain F 1 ≤ Joint.paid F.root 1 := (charge p (i:=1) (by decide)).1
  have y : gain F 2 ≤ Joint.paid F.root 2 := (charge p (i:=2) (by decide)).1
  have t : gain F 4 ≤ Joint.paid F.root 4 := (charge p (i:=4) (by decide)).1
  have d := (gainBound p (i:=5) (by decide)).2.1
  have e := (gainBound p (i:=6) (by decide)).2.1
  have x1 : gain F 1 ≤ 1 := by
    have q := (gainBound p (i:=1) (by decide)).1
    unfold allowance at q; split at q <;> first | omega | split at q <;> omega
  have l := (headCost p).1
  have k : 12 ≤ blockCost F 2 + gain F 1 := (linkCost p (i:=2) (by decide)).2.1
  have s := flowSum p
  have b := (regionalDebt p).2.1
  unfold rightCost rightDebt at b
  dsimp only at b
  suffices Joint.paid F.root 1 + Joint.paid F.root 2 +
        (if Joint.paid F.root 4 = 0 then 0 else 1) = 2 ∧
      Joint.paid F.root 1 ≤ 1 ∧ Joint.paid F.root 2 ≤ 1 ∧
      blockCost F 0 = 21 ∧ blockCost F 2 + Joint.paid F.root 1 = 12 by
    obtain ⟨m,n,v,w,j⟩ := this
    exact ⟨m,n,v,w,j,((headCost p).2.1 w).1⟩
  split at b <;> split <;> split at a <;> omega

theorem tail56 (p : Valid F) :
    22 + (if Joint.paid F.root 4 = 0 then 0 else 1) ≤
    blockCost F 5 + blockCost F 6 + Joint.paid F.root 4 := by
  obtain ⟨l,u,b⟩ := linkCost p (i:=5) (by decide)
  obtain ⟨m,v,_⟩ := linkCost p (i:=6) (by decide)
  rw [show prev 5 = 4 by decide] at u b
  rw [show prev 6 = 5 by decide] at v
  have a : gain F 4 ≤ Joint.paid F.root 4 := (charge p (i:=4) (by decide)).1
  have c : gain F 4 = 2 → 3 ≤ Joint.paid F.root 4 := fun h =>
    (charge p (i:=4) (by decide)).2.1 ((gainBound p (i:=4) (by decide)).2.2.1.mp h)
  have y := (gainBound p (i:=4) (by decide)).2.1
  have z := (gainBound p (i:=5) (by decide)).2.1
  by_cases k : Joint.paid F.root 4 = 0
  · rw [if_pos k];omega
  rw [if_neg k]
  by_cases h : gain F 5 = 2
  · have t := b ((gainBound p (i:=5) (by decide)).2.2.1.mp h)
    have e : cost (W F 4) ≤ Joint.paid F.root 4 := entryPrice p.fr (i:=4) (by decide)
    obtain ⟨q,_,_,_,r,_⟩ := stagePoints F 4
    omega
  omega
end MC.Cut.Strip.Bundle.Stage

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
theorem visibleClean (p : Valid F) (c : Clean F [5,6]) :
    (F.filter fun g => !Triple.quiet (val g)).length + 26 + Joint.paid F 1 + Joint.paid F 2 +
    (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length := by
  let K := fun g => (primary (col 2)).contains (val g)
  have inc : primary (col 2) ⊆ (F.filter K).map val := by
    intro x m
    obtain ⟨g,k,rfl⟩ := hasGate p m
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨k,List.contains_iff_mem.mpr m⟩)
  have cnt := subLen (show (primary (col 2)).Nodup by native_decide) inc
  rw [List.length_map,show (primary (col 2)).length = 4 by decide] at cnt
  have apart (g : Gate) (h : K g) : ¬Seventh.raw F g := by
    have t := List.contains_iff_mem.mp (show (primary (col 2)).contains (val g) from h)
    have q := List.all_eq_true.mp (show (primary (col 2)).all Triple.quiet by native_decide) _ t
    simp [Seventh.raw,q]
  have all (G : List Gate) : (G.filter K).length + (G.filter (Seventh.raw F)).length =
      (G.filter (fun g => K g || Seventh.raw F g)).length := by
    induction G with
    | nil => simp
    | cons g G ih =>
      have d := apart g
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have h := Physical.separate p (by decide) (by decide) c (fun g => K g || Seventh.raw F g) (by
    intro g m u
    rcases Bool.or_eq_true_iff.mp u with v|v
    · exact noOther p (by decide) c m (by decide : 2 ∈ positions) (by decide) (List.contains_iff_mem.mp v)
    obtain ⟨v,n⟩ := Bool.and_eq_true_iff.mp v
    rintro (a|⟨j,t,w⟩)
    · simp [a] at n
    have e := Physical.inside p (by decide) c m t w
    have a : Lens.window j &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by
      simp at t;rcases t with rfl|rfl <;> decide
    unfold seeAt at e
    simp [Triple.quiet,act,Triple.high] at v
    bv_decide)
  rw [←all] at h
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at h
  have := Seventh.price F F
  obtain ⟨d,P,_,e,v,_,_,w⟩ := regionMinimum p
  have a := Bundle.Stage.tail56 v
  have y := Joint.paidSum p.fr
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at y
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at y
  simp [Bundle.Stage.blockCost,Bundle.Stage.unitCost,e] at a
  have x5 := w 5 (by decide)
  have x6 := w 6 (by decide)
  simp [amountIn,show positions = [0,1,2,3,4,5,6,7] by decide,block,dropHigh] at x5 x6
  unfold Joint.paid at *
  omega

theorem columnTwoRank (p : Valid F) (m : g ∈ exits2 F) :
    [4] ⊆ Exterior.boundary F := by
  obtain ⟨h,k⟩ := List.mem_filter.mp m
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
  have t := List.contains_iff_mem.mp (show (primary (col 2)).contains (val g) from u)
  have a : (primary (col 2)).all (fun z => Exterior.tag z == 4) := by native_decide
  have j := Exterior.touch p.ok h (.inl (by simpa using v))
  rw [beq_iff_eq.mp (List.all_eq_true.mp a _ t)] at j
  exact fun _ z => List.mem_singleton.mp z ▸ j

theorem fifteen76 (p : Valid F) (c : Clean F [5,6,7]) (l : F.length ≤ 76) :
    15 ≤ (F.filter Seventh.incoming).length ∧
    46 ≤ (F.filter fun g => !Triple.quiet (val g)).length ∧
    ((F.filter Triple.helper).length = 10 → 48 ≤ (F.filter fun g => !Triple.quiet (val g)).length) := by
  have := (exitPressure76 p l c).1
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (exits2 F).length by omega)
  have y := Exterior.rank p.ok (columnTwoRank p m) (by decide)
  rw [List.length_singleton] at y
  have := Seventh.counts F
  have := highFour p
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := TwoGap.jointTen p
  have u : (F.filter Triple.helper).length ≤ 10 → 7 ≤ (F.filter Seventh.highOnly).length :=
    TwoGap.Shear.seven p
  exact ⟨by omega,by omega,by omega⟩

theorem tight96 (p : Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3])
    (r : routedCost F ≤ 96) :
    F.length = 76 ∧ (spare F).length = 0 ∧ fees F = 12 ∧ (F.filter Triple.helper).length = 10 ∧
    (F.filter Triple.terminal).length = 16 ∧
    Joint.paid F 1 + Joint.paid F 2 + (if Joint.paid F 4 = 0 then 0 else 1) = 2 ∧
    Joint.paid F 1 ≤ 1 ∧ Joint.paid F 2 ≤ 1 ∧
    primary (col 2) ⊆ (exits2 F).map val ∧
    (F.filter Seventh.incoming).length = 15 ∧ (F.filter Seventh.highOnly).length = 7 ∧
    (F.filter fun g => !Triple.quiet (val g)).length = 48 := by
  have k : affected F ⊆ [0,2,3] := by rw [s];decide
  have c := cleanOf F (by decide : [5,6,7] ⊆ positions) k (by decide)
  have w := visibleClean p (cleanOf F (by decide : [5,6] ⊆ positions) k (by decide))
  obtain ⟨_,_,_,P,e,v,t,_⟩ := onlyTwo96 p l s r
  obtain ⟨b,_,cap⟩ := anyRouting76 p l s
  obtain ⟨eq,x,y,_⟩ := Bundle.Stage.paidBoundary v (by omega) (by rw [e];omega)
  rw [e] at eq x y
  have z : (spare F).length = 0 := by change spareCount F [5,6,7] 2 = 0;omega
  have u := arbitraryClean p c
  have a : (bank F).length = Joint.paid F 1 + Joint.paid F 2 + (spare F).length := by
    unfold bank Joint.paid
    simp only [List.length_map,List.length_append]
  have := Triple.sixteen p
  have := Triple.extraCost F
  have := TwoGap.jointTen p
  unfold LastPressure.pressure at u
  unfold fees at b ⊢
  have ten : (F.filter Triple.helper).length = 10 := by omega
  have i := (fifteen76 p c l).1
  have := Seventh.counts F
  have := TwoGap.Shear.seven p (by omega)
  exact ⟨by omega,z,by omega,ten,by omega,eq,x,y,fourExits p c z (by omega),by omega,by omega,by omega⟩
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
