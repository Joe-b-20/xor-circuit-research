import CollapseCost
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Triple (act ext)
open MC.Innovations (sums)
open Physical TwoHoles
noncomputable section

/-- Entries with a nonzero edge and destination on stripes 1,2,4.
When the destination vanishes there, no generator is needed. -/
def extEntry (g : Gate) := incoming g && ext (edge g) != 0 && ext (val g) != 0

def sources124 (F : List Gate) := (F.filter extEntry).map (fun g => ext (edge g))

private theorem unitSum {S : Word} (m : x ∈ S) : x ∈ sums S := by
  induction S with
  | nil => simp at m
  | cons a t ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp m with rfl|h
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero t,BitVec.xor_zero⟩)
    exact .inl (ih h)

private theorem edgeSum (m : g ∈ F) (n : incoming g) (q : ext (val g) ≠ 0) :
    ext (edge g) ∈ sums (sources124 F) := by
  by_cases z : ext (edge g) = 0
  · rw [z];exact Innovations.zero _
  exact unitSum (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,by simp only [extEntry,Bool.and_eq_true,bne_iff_ne];exact ⟨⟨n,z⟩,q⟩⟩))

private theorem extVal (g : Gate) : ext (val g) = ext g.1 ^^^ ext g.2 := by
  unfold ext val
  bv_decide

theorem visible124 (p : Computes F) (m : x ∈ wires F) (n : ¬quiet x) :
    ext x ∈ sums (sources124 F) := by
  revert n
  apply ancestors (P := fun y => ¬quiet y → ext y ∈ sums (sources124 F)) p.1 _ _ m
  · intro y j _ u
    have t : inputs.all (fun x => quiet x || ext x == 0) := by native_decide
    have k := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp t _ j)).resolve_left u
    rw [beq_iff_eq.mp k]
    exact Innovations.zero _
  intro g i a b v
  by_cases z : ext (val g) = 0
  · rw [z];exact Innovations.zero _
  have one : quiet g.1 → ¬quiet g.2 := by
    intro q t
    apply v
    simp only [quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q t ⊢
    unfold val;bv_decide
  rw [extVal]
  by_cases l : quiet g.1
  · have j := edgeSum i (by simp [incoming,v,l]) z
    rw [edge,if_pos l] at j
    exact Innovations.add j (b (one l))
  by_cases r : quiet g.2
  · have j := edgeSum i (by simp [incoming,v,r]) z
    rw [edge,if_neg l] at j
    exact Innovations.add (a l) j
  exact Innovations.add (a l) (b r)

private def core124 := primary (col 1) ++ primary (col 4) ++ (primary (col 3)).take 3

private theorem basis124 :
    core124.length = 11 ∧ core124 ⊆ outputs ∧ core124.all (fun x => !quiet x) ∧
    (primary (col 2)).all (fun y => decide (sums ((y::core124).map ext)).Nodup) := by native_decide

theorem eleven124 (p : Computes F) : 11 ≤ (F.filter extEntry).length := by
  obtain ⟨len,out,nq,_⟩ := basis124
  have y : (sums (core124.map ext)).Nodup := by native_decide
  have incl : sums (core124.map ext) ⊆ sums (sources124 F) := by
    apply Innovations.included
    intro z j
    obtain ⟨w,d,rfl⟩ := List.mem_map.mp j
    exact visible124 p (p.2 _ (out d)) (by simpa using List.all_eq_true.mp nq _ d)
  have bound := Sharing.length_le y (fun _ m => incl m)
  rw [Innovations.sumsize,Innovations.sumsize,List.length_map,len,sources124,List.length_map] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem twelveFamily (p : Valid F) (ex : 0 < (exits2 F).length) :
    ∃ W : Word, W.length = 12 ∧ (sums W).Nodup ∧ sums W ⊆ sums (sources124 F) := by
  obtain ⟨g,h⟩ := List.exists_mem_of_length_pos ex
  obtain ⟨m,u⟩ := List.mem_filter.mp h
  obtain ⟨l,r⟩ := Flow.parents p m
  have t := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp u).1
  have a : ¬quiet g.1 := by simpa using (Bool.and_eq_true_iff.mp u).2
  have b : ¬quiet g.2 := fun k => a ((quietSame2 t).trans k)
  have q : ext (val g) ∈ sums (sources124 F) := by
    rw [extVal];exact Innovations.add (visible124 p.ok l a) (visible124 p.ok r b)
  obtain ⟨len,out,nq,nd⟩ := basis124
  have y := of_decide_eq_true (List.all_eq_true.mp nd _ t)
  have incl : sums ((val g :: core124).map ext) ⊆ sums (sources124 F) := by
    apply Innovations.included
    intro z j
    obtain ⟨w,d,rfl⟩ := List.mem_map.mp j
    rcases List.mem_cons.mp d with rfl|d
    · exact q
    exact visible124 p.ok (p.ok.2 _ (out d)) (by simpa using List.all_eq_true.mp nq _ d)
  exact ⟨_,by rw [List.length_map,List.length_cons,len],y,incl⟩

theorem twelve124 (p : Valid F) (ex : 0 < (exits2 F).length) :
    12 ≤ (F.filter extEntry).length := by
  obtain ⟨W,l,y,incl⟩ := twelveFamily p ex
  have bound := Sharing.length_le y (fun _ m => incl m)
  rw [Innovations.sumsize,Innovations.sumsize,l,sources124,List.length_map] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem fees124 (F : List Gate) :
    (F.filter extEntry).length + (F.filter richGate).length ≤ TwoHoles.fees F := by
  unfold TwoHoles.fees
  induction F with
  | nil => simp
  | cons g t ih =>
    have k : ¬quiet (val g) → ¬act (val g) → Triple.high (val g) ≠ 0 := by
      intro a b c
      exact a (by simp [Triple.quiet,b,c])
    have d : extEntry g → ¬richGate g := by
      simp only [extEntry,richGate,charged,Bool.and_eq_true,Bool.not_eq_true']
      grind only
    have h : extEntry g ∨ richGate g → Triple.feed g || Triple.stray g := by
      simp only [extEntry,richGate,richRoot,charged,incoming,Triple.stray,Triple.feed,
        Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',bne_iff_ne]
      rintro (⟨⟨⟨a,b⟩,_⟩,e⟩|⟨⟨a,_⟩,f,e⟩)
      · by_cases u : act (val g)
        · exact .inl ⟨u,b⟩
        exact .inr ⟨⟨Bool.eq_false_iff.mpr u,e⟩,k (by simp [a]) u⟩
      exact .inr ⟨⟨f,e⟩,k (by simp [a]) (by simp [f])⟩
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem collapseBound (p : Valid F) (cl : Clean F [5,6,7]) (ex : 0 < (exits2 F).length) :
    74 + excess (collapse (base F)) + TwoHoles.full F ≤ F.length := by
  have b := arbitraryClean p cl
  have u := fees124 F
  have j := twelve124 p ex
  have w := collapseCost p
  have id : (TwoHoles.bank F).length = Joint.paid F 1 + Joint.paid F 2 + (TwoHoles.spare F).length := by
    unfold TwoHoles.bank Joint.paid
    simp only [List.length_map,List.length_append]
  unfold LastPressure.pressure at b
  unfold TwoHoles.fees at u
  unfold TwoHoles.full
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
