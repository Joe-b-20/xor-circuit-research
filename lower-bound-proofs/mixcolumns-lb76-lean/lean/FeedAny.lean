import Feed34

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open TwoGap.Shear (odd parity)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F G : List Gate}

private theorem uniqueList (R : Word) :
    ∃ A : Word, A.Nodup ∧ A ⊆ R.map key ∧ A.length + excess R = R.length := by
  induction R with
  | nil => exact ⟨[], by simp,List.Subset.refl _,rfl⟩
  | cons x xs ih =>
    obtain ⟨A,n,s,h⟩ := ih
    rw [List.length_cons,List.map_cons,excess]
    split
    · exact ⟨A,n,fun _ m => List.mem_cons_of_mem _ (s m),by omega⟩
    rename_i u
    exact ⟨key x::A,List.nodup_cons.mpr ⟨fun m => u (s m),n⟩,
      List.cons_subset_cons _ s,by rw [List.length_cons];omega⟩

theorem distinctSub (s : G.Sublist F) :
    (G.filter charged).length + over F ≤ (F.filter charged).length + over G := by
  have i : (base G).Sublist (base F) :=
    List.Sublist.append ((s.filter charged).map val) (List.Sublist.refl _)
  obtain ⟨A,n,k,d⟩ := uniqueList (base G)
  have a := countExcess n (List.Subset.trans k (i.map key).subset)
  unfold over
  let Y := inputs.filter (fun x => !Triple.quiet x)
  change A.length + excess (base G) = ((G.filter charged).map val ++ Y).length at d
  change A.length + excess (base F) ≤ ((F.filter charged).map val ++ Y).length at a
  simp only [List.length_append,List.length_map] at d a
  omega

private theorem stageEntry {x : Mask} (m : x ∈ stage F) : x ∈ wires F ∧ Pure x := by
  induction F with
  | nil => exact ⟨List.mem_append_right _ m,pureInputs _ m⟩
  | cons g F ih =>
    have old (u : x ∈ stage F) : x ∈ wires (g::F) ∧ Pure x :=
      ⟨List.mem_cons_of_mem _ (ih u).1,(ih u).2⟩
    rw [stage] at m
    split at m
    · rename_i a
      rcases List.mem_cons.mp m with rfl|u
      · exact ⟨List.mem_cons_self,singleOK (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a).1).1⟩
      exact old u
    exact old m

private theorem twoEven {I : Word} (f : Zones.feeds (MC.Cut.book 7 I)) (b : Nib) :
    ∃ x ∈ I, nib 7 x ≠ 0 ∧ parity (nib 7 x) = false ∧ nib 7 x ≠ b := by
  let d := (840 : Dict) ||| MC.Cut.flag b
  have no : ¬Zones.feeds d := (show ∀ a : Nib, ¬Zones.feeds (840 ||| MC.Cut.flag a) by native_decide) b
  apply Classical.byContradiction
  intro h
  apply no
  apply Zones.feedsUp _ f
  clear f
  induction I with
  | nil => exact BitVec.zero_or
  | cons x I ih =>
    have test : ∀ a b : Nib, ¬(a ≠ 0 ∧ parity a = false ∧ a ≠ b) →
        MC.Cut.inside a (840 ||| MC.Cut.flag b) := by native_decide
    have k := test (nib 7 x) b (fun u => h ⟨x,List.mem_cons_self,u⟩)
    change MC.Cut.flag (nib 7 x) ||| MC.Cut.book 7 I ||| d = d
    rw [BitVec.or_assoc,ih (fun ⟨y,m,a⟩ => h ⟨y,List.mem_cons_of_mem _ m,a⟩)]
    exact k

/-- Keeping all nonzero mask values through compaction suffices even if
    a particular single-position derivation was deleted as a duplicate. -/
theorem feedAny (p : Computes F) (f : Zones.feeds (MC.Cut.book 7 (stage F))) :
    34 + over F ≤ (F.filter charged).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs p.1 (fun _ m => List.mem_cons_of_mem _ m)
  obtain ⟨G,w,fr,_,s,kept⟩ := Core.discardZero run
  have keep {x : Mask} (m : x ∈ wires F) (n : x ≠ 0) : x ∈ wires G :=
    kept _ (List.mem_append.mpr ((List.mem_append.mp m).imp_right (List.mem_cons_of_mem _))) n
  have v : Valid G := ⟨⟨w,fun x m => keep (p.2 _ m)
    (fun e => (show (0 : Mask) ∉ outputs by native_decide) (e ▸ m))⟩,fr⟩
  have off {x : Mask} (m : x ∈ stage F) (n : nib 7 x ≠ 0) : x ∈ wires G ∧ ¬Triple.act x := by
    obtain ⟨k,u⟩ := stageEntry m
    have h : x &&& stripe 7 = x := u 7 (by decide) n
    refine ⟨keep k (fun e => n (by rw [e];rfl)),?_⟩
    intro a
    simp only [Triple.act,bne_iff_ne] at a
    unfold stripe at h a
    exact a (by bv_decide)
  obtain ⟨x,m,n,a,_⟩ := twoEven f 0
  obtain ⟨y,k,l,b,d⟩ := twoEven f (nib 7 x)
  obtain ⟨i,j⟩ := off m n
  obtain ⟨r,u⟩ := off k l
  obtain ⟨A,e,t,q,z⟩ := tenHigh v i r j u n l a b d.symm
  have := inactive34 v A (by omega) t q z
  have := distinctSub s
  omega

end MC.Cut.Strip.Fold.Triad.Exterior
