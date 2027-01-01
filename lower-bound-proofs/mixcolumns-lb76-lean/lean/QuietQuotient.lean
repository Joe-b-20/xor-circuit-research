import SeparationResult
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
namespace Quotient
/-- Split a quiet signal between the two disjoint windows. -/
def lo (x : Mask) := x &&& TwoHoles.in12
def hi (x : Mask) := x &&& (stripe 4 ||| stripe 5 ||| stripe 6)

def lows : Word := 0 :: (inputs ++ primary (col 2)).map lo

/-- One representative per class on the first window, with free classes fixed. -/
def Fixed (r : Mask → Mask) := ∀ z ∈ lows, r z = 0

/-- Dropping any one of the four fifth rows separates all twelve unit
vectors modulo the span of the remaining seven rows. -/
def rep (d x : Mask) :=
  let P := sums (shortRows.erase d)
  ((0 :: inputs.map hi).filter (fun z => P.contains (x ^^^ z))).headD 0

def norm (r : Mask → Mask) (d x : Mask) :=
  hi x ^^^ (if lo x = 0 then rep d (hi x) else r (lo x))

def leftRows := primary (col 5)
variable {r : Mask → Mask} {d : Mask}

private theorem tab : leftRows.all (fun d =>
    (0 :: inputs.map hi).all (fun z => rep d z == z) &&
    shortRows.all (fun x => rep d (hi x) == 0)) := by native_decide

theorem free (fixr : Fixed r) (hd : d ∈ leftRows) (m : x ∈ inputs) :
    norm r d x = 0 := by
  unfold norm
  split
  · have h := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab d hd)).1
      (hi x) (List.mem_cons_of_mem _ (List.mem_map_of_mem m))
    rw [beq_iff_eq.mp h,BitVec.xor_self];rfl
  · have z := fixr (lo x) (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_left _ m)))
    have a := of_decide_eq_true (List.all_eq_true.mp (show inputs.all (fun x =>
      decide (lo x ≠ 0 → hi x = 0)) by native_decide) x m)
    rw [z,a (by assumption)];rfl

theorem other (fixr : Fixed r) (m : x ∈ primary (col 2)) : norm r d x = 0 := by
  obtain ⟨l,h⟩ := of_decide_eq_true (List.all_eq_true.mp (show (primary (col 2)).all
      (fun x => decide (lo x ≠ 0 ∧ hi x = 0)) by native_decide) x m)
  have z := fixr (lo x) (List.mem_cons_of_mem _ (List.mem_map_of_mem (List.mem_append_right _ m)))
  rw [norm,if_neg l,h,z];rfl

private theorem lowHigh (m : x ∈ shortRows) : lo x = 0 ∧ hi x = x ∧ Triple.quiet x := by
  exact of_decide_eq_true (List.all_eq_true.mp (show shortRows.all (fun x =>
    decide (lo x = 0 ∧ hi x = x ∧ Triple.quiet x)) by native_decide) x m)

theorem demand (r : Mask → Mask) (hd : d ∈ leftRows) (m : x ∈ shortRows) : norm r d x = x := by
  have a := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab d hd)).2 x m
  rw [norm,if_pos (lowHigh m).1,beq_iff_eq.mp a,(lowHigh m).2.1];bv_decide

theorem gen {L : Word} (m : x ∈ L) : x ∈ sums L := by
  induction L with
  | nil => contradiction
  | cons a L ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp m with rfl | k
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero L,BitVec.xor_zero⟩)
    · exact .inl (ih k)

private theorem same (m : x ^^^ y ∈ sums (shortRows.erase d)) : rep d x = rep d y := by
  have p (a b : Mask) (h : a ^^^ b ∈ sums (shortRows.erase d)) (z : Mask)
      (k : a ^^^ z ∈ sums (shortRows.erase d)) : b ^^^ z ∈ sums (shortRows.erase d) := by
    rw [show b ^^^ z = (a ^^^ b) ^^^ (a ^^^ z) by bv_decide]
    exact Innovations.add h k
  unfold rep
  dsimp only
  congr 1
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact ⟨p _ _ m _,p _ _ (by rw [BitVec.xor_comm];exact m) _⟩

theorem relation (r : Mask → Mask) (m : x ^^^ y ∈ shortRows) (n : x ^^^ y ≠ d) :
    x ^^^ y = norm r d x ^^^ norm r d y := by
  obtain ⟨l,h,_⟩ := lowHigh m
  have l' : lo x = lo y := by unfold lo at *;bv_decide
  have h' : hi x ^^^ hi y = x ^^^ y := by unfold hi at *;bv_decide
  have e : rep d (hi x) = rep d (hi y) := same (by
    rw [h'];exact gen ((List.mem_erase_of_ne n).mpr m))
  rw [norm,norm,l',e]; bv_decide

/-- A direct parent of an uncaptured row is charged only when its
normalized value is nonzero. A signal reused for several rows costs once. -/
def direct (F : List Gate) (S : Word) (g : Gate) :=
  Triple.quiet (val g) && !localRows.contains (val g) &&
  F.any (fun u => shortRows.contains (val u) && !S.contains (val u) &&
    (u.1 == val g || u.2 == val g))

def counted (r : Mask → Mask) (d : Mask) (F : List Gate) (S : Word) (g : Gate) :=
  direct F S g && norm r d (val g) != 0

def supply (r : Mask → Mask) (d : Mask) (F : List Gate) (S : Word) :=
  S ++ (F.filter (counted r d F S)).map (fun g => norm r d (val g))

variable {S : Word}

private theorem span (p : Valid F) (fixr : Fixed r) (hd : d ∈ leftRows) (ds : d ∈ S)
    (exc : Exterior.captured F shortRows ⊆ S) (m : x ∈ shortRows) :
    x ∈ sums (supply r d F S) := by
  have k : x ∈ wires F := p.ok.2 _ ((show shortRows ⊆ outputs by native_decide) m)
  apply ancestors (P := fun z => z ∈ shortRows → z ∈ sums (supply r d F S)) p.ok.1 _ _ k m
  · intro z u _ v
    have a := List.all_eq_true.mp (show inputs.all (fun z => !shortRows.contains z) by native_decide) z u
    simp [v] at a
  intro u w a b t
  by_cases paid : val u ∈ S
  · exact gen (List.mem_append_left _ paid)
  have ne : val u ≠ d := fun e => paid (e.symm ▸ ds)
  have qp : Triple.quiet u.1 ∧ Triple.quiet u.2 := by
    apply Classical.byContradiction; intro no
    apply paid; apply exc
    exact List.mem_filter.mpr ⟨t,List.contains_iff_mem.mpr (Exterior.touch p.ok w (by grind))⟩
  obtain ⟨l,j⟩ := Flow.parents p w
  have one (y : Mask) (z : y ∈ wires F) (q : Triple.quiet y)
      (h : y ∈ shortRows → y ∈ sums (supply r d F S))
      (e : u.1 = y ∨ u.2 = y) : norm r d y ∈ sums (supply r d F S) := by
    by_cases eq : norm r d y = 0
    · rw [eq];exact Innovations.zero _
    by_cases row : y ∈ localRows
    · rw [show localRows = primary (col 2) ++ shortRows from List.append_assoc ..] at row
      rcases List.mem_append.mp row with row|row
      · exact (eq (other fixr row)).elim
      rw [demand r hd row];exact h row
    rcases List.mem_append.mp z with m|m
    · obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
      have pay : counted r d F S g := by
        simp only [counted,direct,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne,
          List.any_eq_true,List.contains_iff_mem,
          Bool.or_eq_true,beq_iff_eq]
        exact ⟨⟨⟨q,by simpa using row⟩,u,w,⟨t,by simpa using paid⟩,e⟩,eq⟩
      apply gen
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,pay⟩))
    exact (eq (free fixr hd m)).elim
  rw [val,relation r t ne]
  exact Innovations.add (one _ l qp.1 a (.inl rfl)) (one _ j qp.2 b (.inr rfl))

/-- Eight quiet output rows require eight independent contributions from
captured or set-aside rows and their direct physical predecessors.
No hypothesis on the routing or on mixing the two windows is used. -/
theorem eight (p : Valid F) (fixr : Fixed r) (hd : d ∈ leftRows) (ds : d ∈ S)
    (exc : Exterior.captured F shortRows ⊆ S) :
    8 ≤ S.length + (F.filter (counted r d F S)).length := by
  have a := Innovations.included (L:=shortRows) (fun _ h => span p fixr hd ds exc h)
  have k := MC.Sharing.length_le (show (sums shortRows).Nodup by native_decide) (fun _ x => a x)
  rw [Innovations.sumsize,Innovations.sumsize] at k
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k
  rw [show shortRows.length = 8 by decide,supply,List.length_append,List.length_map] at b
  exact b

/-- All quiet gates except the twelve actual output rows. -/
def aux (g : Gate) := Triple.quiet (val g) && !localRows.contains (val g)
def keys (F : List Gate) := Core.distinctNew lows ((F.filter aux).map (lo ∘ val))

private theorem pick (F : List Gate) :
    ∃ r, Fixed r ∧ ∀ z ∈ keys F, ∃ g ∈ F.filter aux, lo (val g) = z ∧ hi (val g) = r z := by
  have a (z : Mask) : ∃ v, (z ∈ lows → v = 0) ∧
      (z ∈ keys F → ∃ g ∈ F.filter aux, lo (val g) = z ∧ hi (val g) = v) := by
    by_cases m : z ∈ keys F
    · obtain ⟨u,n⟩ := ((Core.newSpec lows _).2.1 z).mp m
      obtain ⟨g,k,h⟩ := List.mem_map.mp u
      exact ⟨_,fun b => (n b).elim,fun _ => ⟨g,k,h,rfl⟩⟩
    exact ⟨0,fun _ => rfl,fun b => (m b).elim⟩
  exact ⟨fun z => (a z).choose,fun z => (a z).choose_spec.1,fun z => (a z).choose_spec.2⟩

def reserve (r : Mask → Mask) (g : Gate) :=
  aux g && !lows.contains (lo (val g)) && hi (val g) == r (lo (val g))

/-- Additional costs never counted by the two rank arguments. -/
def spare (F : List Gate) (S : Word) (g : Gate) :=
  aux g && lows.contains (lo (val g)) && !direct F S g

private theorem split (F G : List Gate) (r : Mask → Mask) (d : Mask) (S : Word) :
    (G.filter (counted r d F S)).length + (G.filter (reserve r)).length +
    (G.filter (spare F S)).length ≤ (G.filter aux).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have h : counted r d F S g → aux g ∧ ¬reserve r g ∧ ¬spare F S g := by
      intro k
      obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp k
      refine ⟨(Bool.and_eq_true_iff.mp a).1,?_,by simp [spare,a]⟩
      intro v
      obtain ⟨t,e⟩ := Bool.and_eq_true_iff.mp v
      have z : lo (val g) ≠ 0 := by intro h;simp [h,lows] at t
      apply bne_iff_ne.mp b
      rw [norm,if_neg z,beq_iff_eq.mp e];bv_decide
    have v : reserve r g → aux g ∧ ¬spare F S g := by simp [reserve,spare];grind
    have u : spare F S g → aux g := fun t => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp t).1).1
    simp only [List.filter_cons]
    grind only [List.length_cons]

theorem directPrice (p : Valid F) (hd : d ∈ leftRows) (ds : d ∈ S)
    (exc : Exterior.captured F shortRows ⊆ S) :
    8 + (keys F).length + (F.filter (spare F S)).length ≤ S.length + (F.filter aux).length := by
  obtain ⟨r,h,w⟩ := pick F
  have sub : keys F ⊆ (F.filter (reserve r)).map (lo ∘ val) := by
    intro z mz
    obtain ⟨g,k,a,b⟩ := w z mz
    have n := (((Core.newSpec lows _).2.1 z).mp mz).2
    obtain ⟨u,v⟩ := List.mem_filter.mp k
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨u,by simp [reserve,v,a,b,n]⟩,a⟩
  have j := subLen (show (keys F).Nodup from (Core.newSpec _ _).1) (fun _ x => sub x)
  rw [List.length_map] at j
  have := eight p h hd ds exc
  have := split F F r d S
  omega

def outs (g : Gate) := localRows.contains (val g)
theorem total (p : Valid F) : 12 + Exterior.visible F + (F.filter aux).length ≤ F.length := by
  have a : localRows ⊆ (F.filter outs).map val := by
    intro x m
    have u := p.ok.2 _ ((show localRows ⊆ outputs by native_decide) m)
    rcases List.mem_append.mp u with k|k
    · obtain ⟨g,v,rfl⟩ := List.mem_map.mp k
      exact List.mem_map_of_mem (List.mem_filter.mpr ⟨v,List.contains_iff_mem.mpr m⟩)
    have := List.all_eq_true.mp (show inputs.all (fun z => !localRows.contains z) by native_decide) x k
    simp [m] at this
  have b := subLen (show localRows.Nodup by native_decide) (fun _ x => a x)
  rw [List.length_map,show localRows.length = 12 by decide] at b
  suffices ∀ G : List Gate, (G.filter outs).length + Exterior.visible G + (G.filter aux).length ≤
      G.length by have := this F;omega
  intro G
  unfold Exterior.visible
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : outs g → Triple.quiet (val g) := fun h =>
      List.all_eq_true.mp (show localRows.all Triple.quiet by native_decide) _ (List.contains_iff_mem.mp h)
    unfold outs at *; unfold aux at *
    simp only [List.filter_cons,Bool.not_eq_true',Bool.and_eq_true]
    grind only [List.length_cons]

theorem price (p : Valid F) (hd : d ∈ leftRows) (ds : d ∈ S)
    (exc : Exterior.captured F shortRows ⊆ S) :
    20 + Exterior.visible F + (keys F).length + (F.filter (spare F S)).length ≤
      F.length + S.length := by
  have := total p
  have := directPrice p hd ds exc
  omega

theorem sevenPrice (p : Valid F) :
    19 + Exterior.visible F + (keys F).length + (F.filter (spare F [])).length ≤
      F.length + (Exterior.captured F shortRows).length := by
  let d : Mask := 0x20203010
  let K := Exterior.captured F shortRows
  have m : d ∈ leftRows := by native_decide
  have h := price p (S:=d::K) m List.mem_cons_self (List.subset_cons_of_subset _ (List.Subset.refl _))
  have a : F.filter (spare F []) ⊆ F.filter (spare F (d::K)) := by
    intro g u
    obtain ⟨v,w⟩ := List.mem_filter.mp u
    obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp w
    refine List.mem_filter.mpr ⟨v,Bool.and_eq_true_iff.mpr ⟨s,?_⟩⟩
    simp only [Bool.not_eq_true'] at *
    apply Classical.byContradiction;intro q
    have v : direct F (d::K) g := by simpa using q
    obtain ⟨c,e⟩ := Bool.and_eq_true_iff.mp v
    obtain ⟨u,j,f⟩ := List.any_eq_true.mp e
    have y : direct F [] g := Bool.and_eq_true_iff.mpr ⟨c,List.any_eq_true.mpr ⟨u,j,
      Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp
        (Bool.and_eq_true_iff.mp f).1).1,by simp⟩,(Bool.and_eq_true_iff.mp f).2⟩⟩⟩
    simp [y] at t
  have q := subLen (List.filter_sublist.nodup (show F.Nodup from ?_)) (fun _ u => a u)
  · rw [List.length_cons] at h; unfold K at *;omega
  exact gatesND p.fr

end Quotient
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
