import LastPair

namespace MC.Cut.Strip.Bundle.Stage
open MC.Short MC.Sharing MC.Reverse MC.Footprint
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section

theorem charge012 {F : Plan} (p : Valid F) (boost : HeadBound F) :
    33 + Joint.paid F.root 3 + Joint.paid F.root 4 + Joint.paid F.root 5 + Joint.paid F.root 6 ≤
      Joint.kept F.root + size F 0 + size F 1 + size F 2 := by
  have s := summary p
  have e4 : toll F 4 = Joint.margin F.root 4 + delta F 4 := rfl
  have x3 := threeBill F
  have x4 := fourBill F
  have x5 := five p
  have x6 := six p
  have x7 := seven p
  have a := returnSeven p boost
  omega

end
end MC.Cut.Strip.Bundle.Stage

namespace MC.Cut.Strip.Fold.Triad.Physical.Tail
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Joint Routes Lens
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {g : Gate} {x y : Mask}

def free34 (x : Mask) := x &&& (stripe 3 ||| stripe 4) = 0

def off56 (x : Mask) := x &&& (stripe 5 ||| stripe 6) = 0

structure Narrow (F : List Gate) : Prop where
  disjoint : ∀ x ∈ wires F, x &&& stripe 6 ≠ 0 → free34 x
  tail : ∀ x ∈ wires F, free34 x → ¬off56 x → x &&& stripe 7 ≠ 0 → x ∈ primary (col 7)

private theorem account (A B P U V : Gate → Bool)
    (d : ∀ g ∈ F, A g → B g → False)
    (y : ∀ g ∈ F, A g ∨ B g → P g ∨ U g ∨ V g) :
    (F.filter A).length + (F.filter B).length ≤
      (F.filter P).length + (F.filter U).length + (F.filter V).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have i := ih (fun x m => d x (List.mem_cons_of_mem g m))
      (fun x m => y x (List.mem_cons_of_mem g m))
    have j := d g List.mem_cons_self
    have k := y g List.mem_cons_self
    simp only [List.filter_cons]
    grind only [List.length_cons]

private theorem noTailTaken (p : Valid F) (c : Clean F [0,1,2,6])
    (m : g ∈ F) (t : ¬off56 (val g)) (u : val g &&& stripe 7 ≠ 0) :
    ¬Taken F [0,1,2,6] g := by
  unfold off56 at t
  rintro (a | ⟨i,hi,q⟩)
  · have n : nib 7 (val g) ≠ 0 := fun e => u (by
      simpa using MC.Cut.extract 7 (by decide) (val g) 0 (e.trans (nib0 7).symm))
    have loc : val g &&& stripe 7 = val g := (stageInfo p.fr).2.2.1 _ a 7 (by decide) n
    have d : stripe 7 &&& (stripe 5 ||| stripe 6) = 0 := by decide
    bv_decide
  have v := inside p (by decide : [0,1,2,6] ⊆ positions) c m hi q
  have w : ∀ i ∈ [0,1,2,6], Lens.window i &&& stripe 7 = 0 ∨
      Lens.window i &&& (stripe 5 ||| stripe 6) = 0 := by native_decide
  have := w i hi
  unfold seeAt at v
  bv_decide

private theorem active34 (g : Gate) : activePair 3 4 g ↔ ¬free34 (val g) := by
  simp only [free34,activePair,active,Bool.or_eq_true,bne_iff_ne]
  bv_decide

private theorem noActiveTaken (p : Valid F) (c : Clean F [0,1,2,6])
    (m : g ∈ F) (a : activePair 3 4 g) (u : val g ∉ stage F) :
    ¬Taken F [0,1,2,6] g := by
  rintro (e | ⟨i,hi,q⟩)
  · exact u e
  have v := inside p (by decide : [0,1,2,6] ⊆ positions) c m hi q
  have z : Lens.window i &&& (stripe 3 ||| stripe 4) = 0 :=
    (show ∀ i ∈ [0,1,2,6], Lens.window i &&& (stripe 3 ||| stripe 4) = 0 by native_decide) i hi
  apply (active34 g).mp a
  unfold free34
  unfold seeAt at v
  bv_decide

private theorem allowance (p : Valid F) (h : affected F ⊆ [3,5,7]) (l : F.length ≤ 77)
    (R : Gate → Bool)
    (valid : ∀ g ∈ F, R g → free34 (val g) ∧ ¬off56 (val g) ∧ val g &&& stripe 7 ≠ 0) :
    (F.filter (activePair 3 4)).length + (F.filter R).length ≤ 32 := by
  let P := fun g => (activePair 3 4 g && !(stage F).contains (val g)) || R g
  have s : [0,1,2,6] ⊆ positions := by decide
  have c := cleanOf F s h (by decide)
  have b := separate p s (by decide) c P (by
    intro g m q
    rcases Bool.or_eq_true_iff.mp q with a | u
    · obtain ⟨k,v⟩ := Bool.and_eq_true_iff.mp a
      exact noActiveTaken p c m k (by simpa using v)
    exact noTailTaken p c m (valid g m u).2.1 (valid g m u).2.2)
  have cnt := account (F:=F) (activePair 3 4) R P (Joint.used (stage F) 3)
    (Joint.used (stage F) 4) (fun g m a r => (active34 g).mp a (valid g m r).1) (by
      intro g _ u
      rcases u with a | r
      · by_cases t : val g ∈ stage F
        · right
          have v := List.contains_iff_mem.mpr t
          exact (Bool.or_eq_true_iff.mp a).imp (fun k => Bool.and_eq_true_iff.mpr ⟨v,k⟩)
            (fun k => Bool.and_eq_true_iff.mpr ⟨v,k⟩)
        exact .inl (Bool.or_eq_true_iff.mpr (.inl (Bool.and_eq_true_iff.mpr ⟨a,by simpa using t⟩)))
      exact .inl (Bool.or_eq_true_iff.mpr (.inr r)))
  have d := planSize F [0,1,2,6]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at b d
  have w := Bundle.Stage.clean0126 (validPlan p) (boosted (validPlan p))
  simp only [show (plan F).root = F from rfl,Joint.paid] at w
  omega

private def mixed (g : Gate) :=
  val g &&& (stripe 3 ||| stripe 4) == 0 &&
  val g &&& (stripe 5 ||| stripe 6) != 0 && val g &&& stripe 7 != 0

private theorem memMixed (q : mixed g) :
    free34 (val g) ∧ ¬off56 (val g) ∧ val g &&& stripe 7 ≠ 0 := by
  simpa only [mixed,free34,off56,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,and_assoc] using q

private theorem inMixed (w : x ∈ wires F) (a : free34 x) (b : ¬off56 x)
    (c : x &&& stripe 7 ≠ 0) : x ∈ (F.filter mixed).map val := by
  rcases List.mem_append.mp w with h | e
  · obtain ⟨g,m,rfl⟩ := List.mem_map.mp h
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,by
      simp only [mixed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
      exact ⟨⟨a,b⟩,c⟩⟩,rfl⟩
  have t := List.all_eq_true.mp
    (show inputs.all (fun y => y &&& (stripe 5 ||| stripe 6) == 0 || y &&& stripe 7 == 0) by
      native_decide) x e
  exact False.elim ((Bool.or_eq_true_iff.mp t).elim
    (fun d => b (beq_iff_eq.mp d)) (fun d => c (beq_iff_eq.mp d)))

theorem narrow (p : Valid F) (h : affected F ⊆ [3,5,7]) (l : F.length ≤ 77) : Narrow F := by
  have s : 3 ∈ positions := by decide
  have z := allowance p h l mixed (fun _ _ q => memMixed q)
  have a : Multi.involved 3 = activePair 3 4 := by rw [Multi.pair_eq]
  rw [← a] at z
  have w : primary (col 7) ⊆ (F.filter mixed).map val := by
    intro x mx
    have t := List.all_eq_true.mp
      (show (primary (col 7)).all (fun x =>
        x &&& (stripe 3 ||| stripe 4) == 0 && x &&& (stripe 5 ||| stripe 6) != 0 &&
        x &&& stripe 7 != 0) by native_decide) x mx
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at t
    exact inMixed (p.ok.2 _ (RankEdit.over _ (by decide : 7 ∈ positions) mx)) t.1.1 t.1.2 t.2
  have nd : (primary (col 7)).Nodup := by native_decide
  have low := subLen nd w
  rw [List.length_map,show (primary (col 7)).length = 4 by rfl] at low
  have u : 28 ≤ (F.filter (Multi.involved 3)).length := Multi.adjacent p s
  constructor
  · intro x m t
    apply Classical.byContradiction
    intro no
    have b : 18 ≤ (F.filter (Multi.both 3)).length := Multi.firstCost p.ok s
    have k := Multi.separated F 3
    have lim : (F.filter (Multi.joining F 3)).length ≤ Multi.rank 3 := by
      change _ ≤ 10
      omega
    have off : (Multi.external 3).all (fun y => y &&& stripe 6 == 0) = true := by native_decide
    have f := Multi.saturated (k:=6) p s lim
      (fun y my => beq_iff_eq.mp (List.all_eq_true.mp off y my)) m no
    have disj : Multi.belt 3 &&& stripe 6 = 0 := by decide
    unfold Multi.outside at f
    bv_decide
  · have perm := Footprint.permOfLen nd w (by
      rw [List.length_map,show (primary (col 7)).length = 4 by rfl]
      omega)
    exact fun _ m b c d => perm.symm.subset (inMixed m b c d)

end MC.Cut.Strip.Fold.Triad.Physical.Tail
