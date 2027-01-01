import LastPair

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {i j : Nat}

private theorem unionLen (A B : Gate → Bool) (e : ∀ g ∈ F, A g → B g → False) :
    (F.filter fun g => A g || B g).length =
    (F.filter A).length + (F.filter B).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have h := ih (fun x m => e x (List.mem_cons_of_mem g m))
    have v := e g List.mem_cons_self
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases a : A g <;> cases b : B g <;> simp [a,b] at v ⊢ <;> omega

private def outsideStage (F : List Gate) (A : Gate → Bool) (g : Gate) :=
  A g && !(stage F).contains (val g)

private theorem countPair (A : Gate → Bool)
    (h : ∀ g ∈ F, A g → active i g ∨ active j g) :
    (F.filter A).length ≤ (F.filter (outsideStage F A)).length +
      Joint.paid F i + Joint.paid F j := by
  suffices ∀ G : List Gate, G ⊆ F →
      (G.filter A).length ≤ (G.filter (outsideStage F A)).length +
        (G.filter (Joint.used (stage F) i)).length +
        (G.filter (Joint.used (stage F) j)).length from this F (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    intro l
    obtain ⟨m,s⟩ := List.cons_subset.mp l
    have y := ih s
    have z : A g → outsideStage F A g ∨ Joint.used (stage F) i g ∨
        Joint.used (stage F) j g := by
      intro a
      by_cases u : val g ∈ stage F
      · have b := List.contains_iff_mem.mpr u
        rcases h g m a with v|v
        · exact .inr (.inl (Bool.and_eq_true_iff.mpr ⟨b,v⟩))
        exact .inr (.inr (Bool.and_eq_true_iff.mpr ⟨b,v⟩))
      exact .inl (Bool.and_eq_true_iff.mpr ⟨a,by simpa using u⟩)
    simp only [List.filter_cons]
    grind only [List.length_cons]

private theorem sevenRows (p : Valid F) (j : Nat) (t : j ∈ positions)
    (d : (primary (col j)).Nodup) :
    4 ≤ (F.filter fun g => (primary (col j)).contains (val g)).length := by
  let R := fun g : Gate => (primary (col j)).contains (val g)
  have r : primary (col j) ⊆ (F.filter R).map val := by
    intro x q
    have y := p.ok.2 x ((Zones.zoneSeeds _ t).2.2 q)
    have h : ∀ i ∈ positions, (primary (col i)).all (fun z => !inputs.contains z) = true := by native_decide
    have non : x ∉ inputs := by simpa using List.all_eq_true.mp (h j t) _ q
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((List.mem_append.mp y).resolve_right non)
    exact List.mem_map_of_mem (f:=val) (List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr q⟩)
  have v := MC.Sharing.length_le (ys:=(F.filter R).map val) d (fun _ m => r m)
  rw [List.length_map,show (primary (col j)).length = 4 from rfl] at v
  exact v

theorem bill357 (p : Valid F) (h : affected F ⊆ [3,5,7])
    (P : Gate → Bool) (c : ∀ g ∈ F, P g → ¬activePair 3 4 g ∧
      (active 5 g ∨ active 6 g) ∧ val g ∉ primary (col 7)) :
    kept F + Bundle.size (plan F) 0 + Bundle.size (plan F) 1 +
      Bundle.size (plan F) 2 + (F.filter (activePair 3 4)).length + 4 +
      (F.filter P).length ≤ F.length + Joint.paid F 3 + Joint.paid F 4 +
      Joint.paid F 5 + Joint.paid F 6 := by
  let A := outsideStage F (activePair 3 4)
  let B := outsideStage F P
  let R := fun g : Gate => (primary (col 7)).contains (val g)
  have s : [0,1,2] ⊆ positions := by decide
  have l := cleanOf F s h (by decide)
  have b := separate p s (by decide) l (fun g => (A g || B g) || R g) (by
    intro g m q
    rcases Bool.or_eq_true_iff.mp q with d|u
    · have pair : (activePair 3 4 g ∨ activePair 5 6 g) ∧ val g ∉ stage F := by
        rcases Bool.or_eq_true_iff.mp d with u|u
        · obtain ⟨a,v⟩ := Bool.and_eq_true_iff.mp u
          exact ⟨.inl a,by simpa using v⟩
        obtain ⟨a,v⟩ := Bool.and_eq_true_iff.mp u
        exact ⟨.inr (Bool.or_eq_true_iff.mpr (c g m a).2.1),by simpa using v⟩
      rintro (u|⟨i,a,v⟩)
      · exact pair.2 u
      have y := inside p s l m a v
      have z := (show ∀ i ∈ [0,1,2],
        Lens.window i &&& (stripe 3 ||| stripe 4 ||| stripe 5 ||| stripe 6) = 0
        by native_decide) i a
      have w := pair.1
      unfold seeAt at y
      simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at w
      bv_decide
    exact noOther p s l m (j:=7) (by decide) (by decide) (List.contains_iff_mem.mp u))
  have q := unionLen (F:=F) (fun g => A g || B g) R (by
    intro g m d v
    have out : val g ∈ primary (col 7) := List.contains_iff_mem.mp v
    rcases Bool.or_eq_true_iff.mp d with w|w
    · have a : activePair 3 4 g := (Bool.and_eq_true_iff.mp w).1
      have nz : (primary (col 7)).all (fun x => x &&& (stripe 3 ||| stripe 4) == 0) = true := by native_decide
      have z := beq_iff_eq.mp (List.all_eq_true.mp nz _ out)
      simp only [activePair,active,Bool.or_eq_true,bne_iff_ne] at a
      bv_decide
    exact (c g m (Bool.and_eq_true_iff.mp w).1).2.2 out)
  have d := unionLen (F:=F) A B (fun g m a b =>
    (c g m (Bool.and_eq_true_iff.mp b).1).1 (Bool.and_eq_true_iff.mp a).1)
  rw [q,d] at b
  have x := countPair (F:=F) (i:=3) (j:=4) (activePair 3 4)
    (fun _ _ a => Bool.or_eq_true_iff.mp a)
  have y := countPair (F:=F) (i:=5) (j:=6) P (fun g m a => (c g m a).2.1)
  have z : 4 ≤ (F.filter R).length := sevenRows p 7 (by decide) (by native_decide)
  have a := planSize F [0,1,2]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b a
  unfold A B at b
  omega

end
end MC.Cut.Strip.Fold.Triad.Physical
