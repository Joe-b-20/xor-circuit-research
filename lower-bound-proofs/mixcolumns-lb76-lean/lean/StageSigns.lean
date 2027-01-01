import TrackSigns
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

def axes8 := axes 1 ++ axes 2

theorem oneAxis (L : List (Nib × Mask)) (a : Nib × Mask) (I : List Nat) :
    (I.map (fun i => (atBit (a::L) i).length)).sum =
      (I.map (fun i => if a.2.getLsbD i then 1 else 0)).sum +
      (I.map (fun i => (atBit L i).length)).sum := by
  induction I with
  | nil => simp
  | cons i I ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    unfold atBit
    rw [List.filter_cons]
    cases z : a.2.getLsbD i <;> simp only [Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega

def countOn (L : List (Nib × Mask)) (I : List Nat) := (I.map (fun i => (atBit L i).length)).sum

theorem allAxes (w : ∀ a ∈ L, a.2 ∈ inputs) : countOn L axes8 ≤ L.length := by
  induction L with
  | nil => exact Nat.le_refl _
  | cons a L ih =>
    have h := ih (fun b m => w b (List.mem_cons_of_mem _ m))
    have c : inputs.all (fun x => decide ((axes8.map (fun i => if x.getLsbD i then 1 else 0)).sum ≤ 1)) := by native_decide
    have z := of_decide_eq_true (List.all_eq_true.mp c _ (w a List.mem_cons_self))
    unfold countOn at h ⊢
    rw [oneAxis,List.length_cons];omega

theorem inputSigns (w : ∀ a ∈ L, a.2 ∈ inputs) (e : Exterior.known L U)
    (q : ∀ i ∈ axes8, reads (atBit L i) = columnSig i) : 16 ≤ L.length + U.length := by
  let f := fun i => U.contains (columnSig i)
  have a (i) (m : i ∈ axes8) : 2 ≤ (atBit L i).length + (if f i then 1 else 0) := by
    have s := q i m
    have tab : axes8.all (fun i => !([0,1,2,4,8] : List Nib).contains (columnSig i)) := by native_decide
    have t : columnSig i ∉ [0,1,2,4,8] := by simpa using List.all_eq_true.mp tab i m
    match j : atBit L i with
    | [] => rw [j,reads] at s;exact (t (s ▸ List.mem_cons_self)).elim
    | [x] =>
      have b : x ∈ atBit L i := by simp [j]
      rw [j,reads,reads,Exterior.zerosR] at s
      have v : f i := by
        have u := e _ (List.mem_filter.mp b).1
        unfold Exterior.cheap at u
        rw [s] at u;exact List.contains_iff_mem.mpr (u.resolve_left t)
      rw [if_pos v];simp
    | _::_::_ => simp only [List.length_cons];omega
  have cost (I : List Nat) (b : I ⊆ axes8) :
      2 * I.length ≤ countOn L I + (I.filter f).length := by
    unfold countOn
    induction I with
    | nil => simp
    | cons i I ih =>
      obtain ⟨m,n⟩ := List.cons_subset.mp b
      have := ih n;have ai := a i m
      rw [List.map_cons,List.sum_cons,List.filter_cons,List.length_cons]
      split <;> split at ai <;> first | contradiction | simp only [List.length_cons] <;> omega | omega
  have t := cost axes8 (List.Subset.refl _)
  have v : ((axes8.filter f).map columnSig).Nodup := by
    have nd : (axes8.map columnSig).Nodup := by native_decide
    exact (List.Sublist.map columnSig List.filter_sublist).nodup nd
  have z : ((axes8.filter f).map columnSig) ⊆ U := by
    intro x m;obtain ⟨i,r,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mp (List.mem_filter.mp r).2
  have k := subLen v z;rw [List.length_map] at k
  rw [show axes8.length = 8 by decide] at t
  have := allAxes w;omega

theorem filteredEq (L : List (Nib × Mask)) (i : Nat) (m : i ∈ axes8) :
    atBit (L.filter touching1or2) i = atBit L i := by
  unfold atBit
  rw [List.filter_filter]
  apply List.filter_congr
  intro a _
  have b : axes8.all (fun i => in12.getLsbD i) := by native_decide
  have t := List.all_eq_true.mp b i m
  have v : a.2.getLsbD i → touching1or2 a := by
    intro u;apply bne_iff_ne.mpr;intro d
    have := congrArg (fun x : Mask => x.getLsbD i) d
    simp [t,u] at this
  exact Bool.eq_iff_iff.mpr (by simp;exact v)

theorem sameReads {T : List (Nib × Mask)} (h : ∀ i, Exterior.single i → subsum T i = subsum L i) (i : Nat) :
    reads (atBit T i) = reads (atBit L i) := by
  have bit (j : Nat) (k : Nib) (s : Exterior.single k) (v : ∀ a : Nib, a &&& k = 0 ↔ a.getLsbD j = false) :
      (reads (atBit T i)).getLsbD j = (reads (atBit L i)).getLsbD j := by
    rw [← readSub T i j k v,← readSub L i j k v,h k s]
  have a := bit 0 1 (by unfold Exterior.single;decide) (by native_decide)
  have b := bit 1 2 (by unfold Exterior.single;decide) (by native_decide)
  have c := bit 2 4 (by unfold Exterior.single;decide) (by native_decide)
  have d := bit 3 8 (by unfold Exterior.single;decide) (by native_decide)
  bv_decide

theorem budgetSigns (p : Valid F)
    (w : ∀ a ∈ L, a.2 ∈ stage F ∨ nib 1 a.2 = 0 ∧ nib 2 a.2 = 0)
    (z : (L.filter touching1or2).length + U.length + Joint.paid F 1 + Joint.paid F 2 ≤ 15)
    (e : Exterior.known L U)
    (a : subsum L 1 = row 2) (b : subsum L 2 = row 10)
    (c : subsum L 4 = row 18) (d : subsum L 8 = row 26) : False := by
  have h : stageLabels F F (L.filter touching1or2) := by
    intro v j;obtain ⟨m,n⟩ := List.mem_filter.mp j
    have st : v.2 ∈ stage F := by
      rcases w _ m with t|⟨t,u⟩
      · exact t
      exfalso;apply bne_iff_ne.mp n
      unfold in12 stripe;unfold nib at t u;bv_decide
    exact ⟨(stageInfo p.fr).2.1 st,st,n⟩
  have k : Exterior.known (L.filter touching1or2) U := fun _ q => e _ (List.mem_filter.mp q).1
  obtain ⟨T,V,y,r,s,j⟩ := traceStage p (List.Subset.refl _) p.ok.1 h k
  have q := inputSigns y r (fun i m => by rw [sameReads s,filteredEq _ _ m];exact actualReads a b c d _)
  unfold stageBill at j;unfold Joint.paid at z;omega
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
