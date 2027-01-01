import ResetParity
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
open Triple (ext)
open Physical TwoHoles Classical
open MC.Innovations (sums)
noncomputable section

theorem excessSub {A B : Word} (h : A.Sublist B) : excess A ≤ excess B := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih =>
    rw [excess]
    omega
  | cons₂ _ h ih =>
    rw [excess,excess]
    have s := (h.map key).subset
    split
    · rename_i m;rw [if_pos (s m)];omega
    omega

theorem resetExtra (J R : Word) :
    excess (collapse (J ++ R)) ≤ excess (collapse R) + J.length := by
  induction J with
  | nil => simp
  | cons x t ih =>
    rw [List.cons_append,collapse,List.length_cons]
    split
    · omega
    rw [excess]
    split <;> omega

theorem resetOver (F : List Gate) :
    excess (collapse (resetRoots F)) ≤ over F + (F.filter reset).length := by
  have a := resetExtra ((F.filter reset).map val) (base F)
  rw [List.length_map] at a
  exact Nat.le_trans a (Nat.add_le_add_right (excessSub (collapse_smaller _)) _)

def inSix (g : Gate) := incoming g && edge g &&& stripe 6 != 0
def rows6 (F : List Gate) := (F.filter inSix).map (fun g => edge g &&& stripe 6)

theorem carry6 (p : Computes F) (m : x ∈ wires F) (n : ¬quiet x) :
    x &&& stripe 6 ∈ sums (rows6 F) := by
  revert n
  apply ancestors p.1 (P:=fun y => ¬quiet y → y &&& stripe 6 ∈ sums (rows6 F)) _ _ m
  · intro y j _ h
    have init : inputs.all (fun v => quiet v || v &&& stripe 6 == 0) := by native_decide
    rw [beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp init _ j)).resolve_left h)]
    exact Innovations.zero _
  intro g j a b z
  rw [show val g &&& stripe 6 = (g.1 &&& stripe 6) ^^^ (g.2 &&& stripe 6) by unfold val;bv_decide]
  have r : incoming g → (edge g &&& stripe 6) ∈ sums (rows6 F) := by
    intro i
    by_cases h : edge g &&& stripe 6 = 0
    · rw [h];exact Innovations.zero _
    exact sumsContains (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨j,Bool.and_eq_true_iff.mpr ⟨i,bne_iff_ne.mpr h⟩⟩))
  by_cases h : quiet g.1
  · have i : incoming g := by simp [incoming,z,h]
    have y := r i
    have w := (edgeData i).2.2
    rw [edge,if_pos h] at y
    rw [tail,if_pos h] at w
    exact Innovations.add y (b w)
  by_cases j : quiet g.2
  · have y := r (by simp [incoming,z,j])
    rw [edge,if_neg h] at y
    exact Innovations.add (a h) y
  exact Innovations.add (a h) (b j)

theorem threeSix (p : Computes F) : 3 ≤ (F.filter inSix).length := by
  let A := (primary (col 7)).take 3
  let B := A.map (fun y => y &&& stripe 6)
  have nd : (sums B).Nodup := by native_decide
  have size : B.length = 3 := by native_decide
  have incl : sums B ⊆ sums (rows6 F) := by
    apply Innovations.included
    intro y h
    obtain ⟨z,k,rfl⟩ := List.mem_map.mp h
    exact carry6 p (p.2 _ ((by native_decide : A ⊆ outputs) k))
      (by simpa using List.all_eq_true.mp (by native_decide : A.all fun x => !quiet x) _ k)
  have d := Sharing.length_le nd (fun _ h => incl h)
  rw [Innovations.sumsize,Innovations.sumsize,size,rows6,List.length_map] at d
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp d

/-- Every quiet wire mixing stripe 6 with one of stripes 1,2,4
must have been produced by a spare gate. -/
theorem mixedSix (p : Valid F) (cl : Clean F [5,6,7]) (m : x ∈ wires F)
    (q : quiet x) (a : x &&& stripe 6 ≠ 0) (b : ext x ≠ 0) :
    x ∈ (TwoHoles.spare F).map val := by
  have o : x ∉ primary (col 2) := by
    intro h
    exact a (beq_iff_eq.mp (List.all_eq_true.mp
      (by native_decide : (primary (col 2)).all fun z => z &&& stripe 6 == 0) _ h))
  have u : x ∉ stage F := by
    intro k
    have r := Six.localPure p k 6 (by decide) a
    unfold ext stripe at b
    unfold stripe at r
    bv_decide
  have z : x ∉ inputs := fun s => u ((stageInfo p.fr).1 s)
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right z)
  apply List.mem_map_of_mem
  apply List.mem_filter.mpr;refine ⟨k,decide_eq_true ?_⟩
  simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
  refine ⟨?_,by simp [q.1],by simp [Triple.stray,q.2],o⟩
  rintro (j|⟨j,f,d⟩)
  · contradiction
  have t := Physical.inside p (by decide) cl k f d
  have t' : Lens.window j &&& stripe 6 = 0 ∨
      Lens.window j &&& (stripe 1 ||| stripe 2 ||| stripe 4) = 0 := by
    simp at f;rcases f with rfl|rfl|rfl <;> decide
  unfold Lens.seeAt at t
  unfold ext at b
  bv_decide

theorem resetOutside (p : Valid F) (cl : Clean F [5,6,7]) (ns : (TwoHoles.spare F).length = 0) :
    (F.filter extEntry).length + (F.filter reset).length + 3 ≤ (F.filter incoming).length := by
  have c (G : List Gate) (sub : G ⊆ F) :
      (G.filter extEntry).length + (G.filter reset).length + (G.filter inSix).length ≤
        (G.filter incoming).length := by
    induction G with
    | nil => simp
    | cons g t ih =>
      obtain ⟨j,s⟩ := List.cons_subset.mp sub
      have := ih s
      have clear : inSix g → ext (edge g) = 0 := by
        intro h
        obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
        have e : edge g ∈ labels F := List.mem_map_of_mem (List.mem_filter.mpr ⟨j,u⟩)
        obtain ⟨m,q⟩ := labelQuiet p e
        apply Classical.byContradiction
        intro bad
        have w := List.length_pos_of_mem (mixedSix p cl m q (bne_iff_ne.mp v) bad)
        rw [List.length_map,ns] at w
        omega
      have el : extEntry g → incoming g ∧ ¬reset g ∧ ¬inSix g := by
        intro h
        obtain ⟨i,l⟩ := Bool.and_eq_true_iff.mp h
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp i
        exact ⟨a,fun v => bne_iff_ne.mp l (resetDry v),fun v => bne_iff_ne.mp b (clear v)⟩
      have re : reset g → incoming g ∧ ¬inSix g := fun h =>
        ⟨resetIncoming h,fun v => bne_iff_ne.mp (Bool.and_eq_true_iff.mp h).2 (clear v)⟩
      have si : inSix g → incoming g := fun h => (Bool.and_eq_true_iff.mp h).1
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have := c F (List.Subset.refl _)
  have := threeSix p.ok
  omega

theorem resetExact (p : Valid F) (cl : Clean F [5,6,7]) (ns : (TwoHoles.spare F).length = 0)
    (sat : F.length ≤ 62 + excess (collapse (resetRoots F)) + TwoHoles.full F + (F.filter extEntry).length) :
    excess (collapse (resetRoots F)) = over F + (F.filter reset).length ∧
    (F.filter incoming).length = (F.filter extEntry).length + (F.filter reset).length + 3 ∧
    (F.filter charged).length = over F + 33 := by
  have c56 : Clean F [5,6] := fun i h => cl i ((by decide : [5,6] ⊆ [5,6,7]) h)
  have sp : ordinarySpare F := fun _ m => by have := List.length_pos_of_mem m;omega
  have d := visibleSpare p c56 sp
  have w := Seventh.counts F
  rw [Nat.add_assoc,←split_charge] at w
  have q := resetOutside p cl ns
  have a := (resetParity p cl sat).1
  have r := resetOver F
  unfold TwoHoles.full at sat
  omega
end
end MC.Cut.Strip.Fold.Triad.Exterior
