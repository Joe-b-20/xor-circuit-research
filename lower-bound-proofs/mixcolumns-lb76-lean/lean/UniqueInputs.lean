import CrossingCertificate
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
open TwoHoles Core.Trim
open MC.Innovations (sums)
noncomputable section

private theorem useQuietExcept (m : x ∈ labels F) (q : quiet x)
    (k : (quiet x ≠ true ∨ x = y) → exterior x ∈ sums ((labels F).filter (· != y))) :
    exterior x ∈ sums ((labels F).filter (· != y)) := by
  by_cases e : x = y
  · exact k (.inr e)
  have fixed : exterior x = x := by
    simp only [quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q
    unfold exterior stripe at *
    bv_decide
  rw [fixed]
  suffices ∀ R : Word, x ∈ R → x ∈ sums R from this _ (List.mem_filter.mpr ⟨m,bne_iff_ne.mpr e⟩)
  intro R
  induction R with
  | nil => simp
  | cons a as ih =>
    intro k
    apply List.mem_append.mpr
    rcases List.mem_cons.mp k with rfl|u
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    exact .inl (ih u)

/-- A quiet value obtained from two visible operands can be removed from the
    incoming labels without shrinking the span of visible wires. -/
theorem spanWithoutCancelled (p : Valid F) (mg : g ∈ F)
    (l : quiet g.1 ≠ true) (r : quiet g.2 ≠ true) (m : x ∈ wires F) :
    (quiet x ≠ true ∨ x = val g) → exterior x ∈ sums ((labels F).filter (· != val g)) := by
  apply ancestors (P := fun y =>
    (quiet y ≠ true ∨ y = val g) → exterior y ∈ sums ((labels F).filter (· != val g))) p.ok.1 _ _ m
  · intro y my _ nq
    have no : y ≠ val g := Ne.symm ((List.nodup_append.mp (MC.Dual.wiresND p.fr)).2.2
      _ (List.mem_map_of_mem mg) _ my)
    have start : inputs.all fun a => quiet a || exterior a == 0 := by native_decide
    have v := List.all_eq_true.mp start _ my
    rw [beq_iff_eq.mp ((Bool.or_eq_true_iff.mp v).resolve_left (nq.resolve_right no))]
    exact Innovations.zero _
  intro h mh a b q
  rw [show exterior (val h) = exterior h.1 ^^^ exterior h.2 by unfold exterior val;bv_decide]
  rcases q with nq|e
  · have one : quiet h.1 = true → quiet h.2 ≠ true := by
      intro u v
      apply nq
      rw [keyZero,val,keyAdd,(keyZero _).mp u,(keyZero _).mp v,BitVec.xor_self]
      rfl
    by_cases s : quiet h.1 = true
    · have w : h.1 ∈ labels F :=
        List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨mh,by simp [incoming,nq,s]⟩,by simp [edge,s]⟩
      exact Innovations.add (useQuietExcept w s a) (b (.inl (one s)))
    by_cases t : quiet h.2 = true
    · have w : h.2 ∈ labels F :=
        List.mem_map.mpr ⟨h,List.mem_filter.mpr ⟨mh,by simp [incoming,nq,t]⟩,by simp [edge,s]⟩
      exact Innovations.add (a (.inl s)) (useQuietExcept w t b)
    exact Innovations.add (a (.inl s)) (b (.inl t))
  have d := sameGate p.fr mg mh e
  subst h
  exact Innovations.add (a (.inl l)) (b (.inl r))

/-- At the rank minimum, no quiet wire produced by cancellation of visible
    operands can itself label an incoming gate. -/
theorem noCancelledLabel (p : Valid F) (ex : 0 < (exits2 F).length)
    (num : (F.filter incoming).length = 15) (m : g ∈ F) (n : ¬quiet g.1) :
    val g ∉ labels F := by
  intro j
  have q := (labelQuiet p j).2
  have t : quiet g.2 ≠ true := by
    intro a
    rw [keyZero,val,keyAdd,(keyZero _).mp a] at q
    have zz : key g.1 ^^^ (0 : Mask) = key g.1 := BitVec.xor_zero
    rw [zz] at q
    exact n ((keyZero _).mpr q)
  obtain ⟨h,mh⟩ := List.exists_mem_of_length_pos ex
  have k : (labels F).length = 15 := by rw [labels,List.length_map,num]
  obtain ⟨len,_⟩ := ExitBasis.fromExit p mh (L := (labels F).filter (· != val g))
    (by rw [←k]; exact List.length_filter_le _ _)
    (fun _ mx u => spanWithoutCancelled p m n t mx (.inl u))
  exact (bne_iff_ne.mp (List.length_filter_eq_length_iff.mp (len.trans k.symm) _ j)) rfl

#print axioms noCancelledLabel

private theorem injectiveLabels (nd : (F.map edge).Nodup) :
    ∀ g ∈ F, ∀ h ∈ F, edge g = edge h → g = h := by
  induction F with
  | nil => simp
  | cons a F ih =>
    obtain ⟨z,k⟩ := List.nodup_cons.mp nd
    intro g mg h mh e
    rcases List.mem_cons.mp mg with rfl|u <;> rcases List.mem_cons.mp mh with rfl|v
    · rfl
    · exact (z (List.mem_map.mpr ⟨_,v,e.symm⟩)).elim
    · exact (z (List.mem_map.mpr ⟨_,u,e⟩)).elim
    exact ih k _ u _ v e

theorem inputBitAvoid (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, val g ∉ labels F)
    (i : Nat) (mi : i ∈ axes8) (j : x ∈ labels F) (b : x.getLsbD i) :
    x = MC.unit i := by
  obtain ⟨w,q,no⟩ := (safeLabels p out num).2 _ j
  have inp : x ∈ inputs := by
    rcases List.mem_append.mp w with u|u
    · obtain ⟨g,m,rfl⟩ := List.mem_map.mp u
      have nonzero : val g &&& in12 ≠ 0 := by
        intro z
        have t := List.all_eq_true.mp (show axes8.all (fun j => in12.getLsbD j) by native_decide) _ mi
        have v := congrArg (fun a : Mask => a.getLsbD i) z
        simp [t,b] at v
      have aux : aux2 g := by simp [aux2,q,no]; exact nonzero
      exact (bad _ (List.mem_filter.mpr ⟨m,aux⟩) j).elim
    exact u
  rcases List.mem_append.mp mi with r|r
  · exact (axisInfo (t:=1) (by decide) r).2.1 _ inp b
  exact (axisInfo (t:=2) (by decide) r).2.1 _ inp b

theorem avoidCancelled (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, ¬quiet g.1) :
    ∀ g ∈ F.filter aux2, val g ∉ labels F := fun g m =>
  noCancelledLabel p (existsExit out) num (List.mem_filter.mp m).1 (bad g m)

theorem inputBitOf (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, ¬quiet g.1)
    (i : Nat) (mi : i ∈ axes8) (j : x ∈ labels F) (b : x.getLsbD i) :
    x = MC.unit i :=
  inputBitAvoid p out num (avoidCancelled p out num bad) i mi j b

/-- If no auxiliary touching either stripe labels an incoming
    gate, then each of the eight input bits occurs once. -/
theorem uniqueInputAvoid (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, val g ∉ labels F)
    (i : Nat) (mi : i ∈ axes8) :
    ∃ g ∈ F.filter incoming, edge g = MC.unit i ∧ (edge g).getLsbD i ∧
      ∀ h ∈ F.filter incoming, (edge h).getLsbD i → h = g := by
  obtain ⟨a,h,b⟩ := forcedLabelBit p out (L := (labels F).map fun x => ((0:Nib),x))
    (by simp [List.map_map,Function.comp_def]) i mi
  have j : a.2 ∈ labels F := by
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp (List.mem_filter.mp
      (List.mem_filter.mp (List.mem_filter.mp h).1).1).1
    exact k
  obtain ⟨g,m,e⟩ := List.mem_map.mp j
  have d := e.trans (inputBitAvoid p out num bad i mi j b)
  refine ⟨g,m,d,by rw [e];exact b,?_⟩
  intro h mh bh
  have t := inputBitAvoid p out num bad i mi (x:= edge h) (List.mem_map_of_mem mh) bh
  exact injectiveLabels (srcND (safeLabels p out num).1) _ mh _ m (t.trans d.symm)

theorem uniqueInputOf (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (bad : ∀ g ∈ F.filter aux2, ¬quiet g.1)
    (i : Nat) (mi : i ∈ axes8) :
    ∃ g ∈ F.filter incoming, edge g = MC.unit i ∧ (edge g).getLsbD i ∧
      ∀ h ∈ F.filter incoming, (edge h).getLsbD i → h = g :=
  uniqueInputAvoid p out num (avoidCancelled p out num bad) i mi

theorem uniqueInput (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (i : Nat) (mi : i ∈ axes8) :
    ∃ g ∈ F.filter incoming, edge g = MC.unit i ∧ (edge g).getLsbD i ∧
      ∀ h ∈ F.filter incoming, (edge h).getLsbD i → h = g := by
  apply uniqueInputOf p out num _ i mi
  intro h m
  have := List.length_pos_of_mem m
  omega

#print axioms uniqueInputOf
#print axioms uniqueInput
end
end MC.Cut.Strip.Fold.Triad.Exterior
