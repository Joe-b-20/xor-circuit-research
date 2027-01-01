import PureTriple

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
variable {F : List Gate} {i : Nat}

/-- In a stripe with positive stage cost, follow paid operands back to
the first stage XOR in that stripe. Both its parents must be inputs. -/
private theorem firstPaidSeven (p : Valid F) (hi : i ∈ positions) (paid : 1 ≤ Joint.paid F i) :
    ∃ g ∈ F, val g ∈ stage F ∧ val g &&& stripe i ≠ 0 ∧
      val g &&& stripe i = val g ∧ g.1 ∈ inputs ∧ g.2 ∈ inputs := by
  obtain ⟨g,mg⟩ := List.exists_mem_of_length_pos
    (show 0 < (F.filter (Joint.used (stage F) i)).length from paid)
  obtain ⟨k,t⟩ := List.mem_filter.mp mg
  obtain ⟨s,n⟩ := Bool.and_eq_true_iff.mp t
  let Q := ∃ g ∈ F, val g ∈ stage F ∧ val g &&& stripe i ≠ 0 ∧
      val g &&& stripe i = val g ∧ g.1 ∈ inputs ∧ g.2 ∈ inputs
  have pure (x : Mask) (m : x ∈ stage F) (a : x &&& stripe i ≠ 0) :
      x &&& stripe i = x := by
    have nz : nib i x ≠ 0 := fun d => a (by
      rw [extract _ hi x 0 (d.trans (nib0 _).symm)];simp)
    exact (stageInfo p.fr).2.2.1 x m i hi nz
  have w : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem k)
  suffices val g ∈ stage F → val g &&& stripe i ≠ 0 → val g ∉ inputs → Q from
    this (List.contains_iff_mem.mp s) (bne_iff_ne.mp n) (fresh_outside p.fr _ (List.mem_map_of_mem k))
  apply ancestors (P := fun x => x ∈ stage F → x &&& stripe i ≠ 0 → x ∉ inputs → Q) p.ok.1 _ _ w
  · intro x m _ _ _ o;exact (o m).elim
  intro a m left right st b out
  have e := pure _ st b
  obtain ⟨u,v⟩ := (stageInfo p.fr).2.2.2.1 _ m st
  have l : a.1 &&& stripe i ≠ 0 := by
    intro zero
    have d : a.2 &&& stripe i ≠ 0 := by unfold val at b;bv_decide
    have q := pure _ v d
    have eq : val a = a.2 := by unfold val at e ⊢;bv_decide
    exact (Nat.lt_irrefl _ (eq ▸ (Core.Trim.stampEarly p.ok.1 p.fr m).2))
  have r : a.2 &&& stripe i ≠ 0 := by
    intro zero
    have q := pure _ u l
    have eq : val a = a.1 := by unfold val at e ⊢;bv_decide
    exact (Nat.lt_irrefl _ (eq ▸ (Core.Trim.stampEarly p.ok.1 p.fr m).1))
  by_cases x : a.1 ∈ inputs
  · by_cases y : a.2 ∈ inputs
    · exact ⟨a,m,st,b,e,x,y⟩
    exact right v r y
  exact left u l x


noncomputable section
variable {g : Gate}

private theorem paidAt (p : Valid F) (k : i ∈ [1,2]) (u : Joint.used (stage F) i g) :
    val g ∈ stage F ∧ val g &&& stripe i = val g ∧ val g &&& stripe i ≠ 0 ∧ pure2 g := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp u
  have m := List.contains_iff_mem.mp a
  have n := bne_iff_ne.mp b
  have s : i ∈ positions := by simp at k;rcases k with rfl|rfl <;> decide
  have nz : nib i (val g) ≠ 0 := fun q => n (by
    rw [MC.Cut.extract _ s (val g) 0 (q.trans (nib0 i).symm)];simp)
  have e : val g &&& stripe i = val g := (stageInfo p.fr).2.2.1 _ m i s nz
  have dir : seeAt 2 (val g) = val g ∧ Triple.quiet (val g) ∧ val g &&& TwoHoles.in12 ≠ 0 := by
    have w : Lens.window 2 = TwoHoles.in12 := by decide
    have j : stripe i &&& TwoHoles.in12 = stripe i := by
      simp at k;rcases k with rfl|rfl <;> decide
    have h : stripe i &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by
      simp at k;rcases k with rfl|rfl <;> decide
    simp only [seeAt,Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
      bne_eq_false_iff_eq,beq_iff_eq]
    bv_decide
  have off : val g ∉ primary (col 2) := by
    intro t
    have tab : (primary (col 2)).all (fun x => x &&& stripe i != x) := by
      simp at k;rcases k with rfl|rfl <;> native_decide
    exact bne_iff_ne.mp (List.all_eq_true.mp tab _ t) e
  have aux : TwoHoles.aux2 g := Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨dir.2.1,bne_iff_ne.mpr dir.2.2⟩,by simpa using off⟩
  exact ⟨m,e,n,Bool.and_eq_true_iff.mpr ⟨aux,beq_iff_eq.mpr dir.1⟩⟩

private theorem billing (p : Valid F) :
    Joint.paid F 1 + Joint.paid F 2 ≤ (F.filter pure2).length ∧
    (Joint.paid F 1 + Joint.paid F 2 = (F.filter pure2).length →
      ∀ g ∈ F, pure2 g → val g ∈ stage F) := by
  let bin := F.filter (Joint.used (stage F) 1) ++ F.filter (Joint.used (stage F) 2)
  have len : bin.length = Joint.paid F 1 + Joint.paid F 2 := List.length_append
  have nd : bin.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨(gatesND p.fr).filter _,(gatesND p.fr).filter _,?_⟩
    intro x u y v eq
    subst y
    have e := (paidAt p (i:=1) (by decide) (List.mem_filter.mp u).2).2.1
    have n := (paidAt p (i:=2) (by decide) (List.mem_filter.mp v).2).2.2.1
    have dis : stripe 1 &&& stripe 2 = 0 := by decide
    bv_decide
  have all (g) (m : g ∈ bin) : g ∈ F.filter pure2 ∧ val g ∈ stage F := by
    rcases List.mem_append.mp m with u|v
    · obtain ⟨k,t⟩ := List.mem_filter.mp u
      obtain ⟨w,_,_,z⟩ := paidAt p (i:=1) (by decide) t
      exact ⟨List.mem_filter.mpr ⟨k,z⟩,w⟩
    obtain ⟨k,t⟩ := List.mem_filter.mp v
    obtain ⟨w,_,_,z⟩ := paidAt p (i:=2) (by decide) t
    exact ⟨List.mem_filter.mpr ⟨k,z⟩,w⟩
  have sub : bin ⊆ F.filter pure2 := fun _ m => (all _ m).1
  rw [←len]
  refine ⟨subLen nd sub,?_⟩
  intro e g u q
  apply Classical.byContradiction;intro n
  have off : g ∉ bin := fun m => n (all g m).2
  have z := subLen (List.nodup_cons.mpr ⟨off,nd⟩)
    (List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨u,q⟩,sub⟩)
  rw [List.length_cons] at z
  omega

/-- With three paid gates on each of the first two non-key stripes,
    a single imported value cannot account for the four local targets
    without at least one further helper. -/
theorem sevenPure (p : Valid F) (m : 2 ∈ affected F) (z : 2 ∉ branchBlocks F)
    (a : 3 ≤ Joint.paid F 1) (b : 3 ≤ Joint.paid F 2) :
    7 ≤ (F.filter pure2).length := by
  apply Nat.le_of_not_gt;intro n
  obtain ⟨l,t⟩ := billing p
  have thin := t (by omega)
  have count := triples p m z thin
  have sub : F.filter special ⊆ F.filter (Joint.used (stage F) 2) := by
    intro h u
    obtain ⟨k,r⟩ := List.mem_filter.mp u
    obtain ⟨y,v⟩ := Bool.and_eq_true_iff.mp r
    obtain ⟨q,e⟩ := Bool.and_eq_true_iff.mp y
    have w := thin h k q
    have ne : val h ≠ 0 := by
      intro eq
      rw [eq] at v
      exact (by native_decide : (0 : Mask) ∉ ((primary (col 2)).map (fun x => x &&& stripe 2)))
        (List.contains_iff_mem.mp v)
    have off : val h &&& stripe 2 ≠ 0 := fun d => ne ((beq_iff_eq.mp e).symm.trans d)
    exact List.mem_filter.mpr ⟨k,Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr w,bne_iff_ne.mpr off⟩⟩
  obtain ⟨g,k,w,h,_,u,v⟩ := firstPaidSeven p (i:=2) (by decide) (by omega)
  have off : g ∉ F.filter special := by
    intro q
    have r := (Bool.and_eq_true_iff.mp (List.mem_filter.mp q).2).2
    have tab : inputs.all (fun x => inputs.all (fun y =>
      !((primary (col 2)).map (fun x => x &&& stripe 2)).contains (x ^^^ y))) := by native_decide
    have t := List.all_eq_true.mp (List.all_eq_true.mp tab _ u) _ v
    simp only [Bool.not_eq_true'] at t
    exact Bool.false_ne_true (t.symm.trans r)
  have mem : g ∈ F.filter (Joint.used (stage F) 2) := List.mem_filter.mpr
    ⟨k,Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr w,bne_iff_ne.mpr h⟩⟩
  have bill := subLen (List.nodup_cons.mpr ⟨off,(gatesND p.fr).filter _⟩)
    (List.cons_subset.mpr ⟨mem,sub⟩)
  rw [List.length_cons] at bill
  unfold Joint.paid at *
  omega
#print axioms sevenPure
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
