import CorePatches
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 5000000
noncomputable section
open Classical
variable {gs : List Gate} {h i x y z : Mask} {Q : Word}

/-- Even a two-edge path synchronizes the projected descriptions. -/
theorem sync (a : Near x 4) (b : Near y 4) (c : Near z 4)
    (p : x = z ∨ Five.Link true gs x z) (r : y = z ∨ Five.Link true gs y z) :
    Near (x ^^^ y) 4 ∧ debt x y = 0 := by
  have u : (x ^^^ z) ^^^ (y ^^^ z) = x ^^^ y := by bv_decide
  exact ⟨u ▸ (linked p).add (linked r),Classical.byContradiction
    (fun n => noCommon a b c n p r)⟩

theorem singleCut (n : Q.Nodup) (s : ∀ w ∈ Q, Near w 4) (a : x ∈ Q) (b : y ∈ Q)
    (k : ApartAt x y) : 2*Q.length ≤ (holes true gs Q).length+2 := by
  have t := cutSize (gs:=gs) (A:=[x]) (B:=[y]) (t:=1) (by simp) (by simp) rfl rfl
    (by intro r i l j;rw [List.mem_singleton.mp i,List.mem_singleton.mp j];exact blockRay (s _ a) (s _ b) k)
    n (by simp [a]) (by simp [b]) (by
      intro z m r i l j
      rw [List.mem_singleton.mp i,List.mem_singleton.mp j]
      exact separateRay (s _ a) (s _ b) (s _ m) k)
  simpa using t

theorem reaches (s : Outer gs) (a : x ∈ close gs) (b : y ∈ close gs) (c : z ∈ close gs)
    (k : ApartAt x y) :
    (x = z ∨ Five.Link true gs x z) ∨ (y = z ∨ Five.Link true gs y z) := by
  apply Classical.byContradiction; intro bad
  have n := shortND s
  have u : x ≠ z := fun e => bad (.inl (.inl e))
  have v : y ≠ z := fun e => bad (.inr (.inl e))
  have d : x ≠ y := fun e => blockRay (gs:=gs) (shortInfo _ a) (shortInfo _ b) k (.inl e)
  have t := singleCut (gs:=gs) (n.erase z) (fun _ l => shortInfo _ (List.mem_of_mem_erase l))
    ((List.mem_erase_of_ne u).mpr a) ((List.mem_erase_of_ne v).mpr b) k
  have p := Dense.remove (W:=[x,y]) (gs:=gs) (t:=true) n c (by simp [d])
    (by simp [a,b]) (by simp [Ne.symm u,Ne.symm v]) (by
      intro w m j
      simp only [List.mem_cons,List.not_mem_nil,or_false] at m
      rcases m with rfl|rfl
      · exact bad (.inl (.inr j.sym))
      exact bad (.inr (.inr j.sym)))
  have r := (costs s).upper
  unfold lossQ at r
  rw [List.length_erase_of_mem c] at t
  simp only [List.length_cons,List.length_nil] at p
  omega

theorem thick (s : Outer gs) (a : h ∈ shadow gs)
    (large : 2*(close gs).length ≤ lossQ gs+2) : 2 ≤ (patch gs h).length := by
  obtain ⟨x,f⟩ := hasPatch s a
  have t := (costs s).big large
  by_cases j : (patch gs h).length = 1
  · exact (t.2.2.1 (f j).1 (f j).2.1).elim
  omega

theorem shadowSync (s : Outer gs) (a : h ∈ shadow gs) (b : i ∈ shadow gs)
    (k : Near (h ^^^ i) 4) : debt h i = 0 := by
  apply Classical.byContradiction;intro n
  have off := Bridge.apart (gs:=gs) k n
  have xy {x y} (m : x ∈ patch gs h) (r : y ∈ patch gs i) : ApartAt x y := by
    intro t;rw [wideDebt k m r t];exact n
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (hasPatch s a).1
  obtain ⟨y,r⟩ := List.exists_mem_of_length_pos (hasPatch s b).1
  have g : 2*(close gs).length ≤ lossQ gs+2 :=
    singleCut (shortND s) shortInfo (patchClose _ _ m) (patchClose _ _ r) (xy m r)
  have big := thick s a g
  have more := thick s b g
  have sub : patch gs h ++ patch gs i ⊆ close gs :=
    List.append_subset.mpr ⟨patchClose _ _,patchClose _ _⟩
  have len := subLen (List.nodup_append.mpr ⟨patchND s.c.fr h,patchND s.c.fr i,
    fun _ p _ q e => off _ p _ q (.inl e)⟩) sub
  rw [List.length_append] at len
  have f := List.take_sublist (l:=patch gs h) 2
  have j := List.take_sublist (l:=patch gs i) 2
  have bill := cutSize (gs:=gs) (A:=(patch gs h).take 2) (B:=(patch gs i).take 2) (t:=2)
    ((patchND s.c.fr h).sublist f) ((patchND s.c.fr i).sublist j)
    (by simp [Nat.min_eq_left big]) (by simp [Nat.min_eq_left more])
    (fun _ l _ m => off _ (f.subset l) _ (j.subset m))
    (shortND s) (fun _ l => patchClose _ _ (f.subset l))
    (fun _ l => patchClose _ _ (j.subset l)) (by
      intro z u x l y p
      exact separateRay (patchInfo (f.subset l)).1 (patchInfo (j.subset p)).1
        (shortInfo _ u) (xy (f.subset l) (j.subset p)))
  have l := (costs s).upper
  unfold lossQ at l
  omega
end
#print axioms MC.Island.shadowSync
end MC.Island
