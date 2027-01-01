import CoreWidth
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 6200000
noncomputable section
open Classical
variable {gs : List Gate} {h x y z e : Mask} {g : Gate}

theorem onClose (m : x ∈ wires gs) (o : oddMask x = false) (u : Near x 4)
    (v : ¬Near x 2) : x ∈ close gs :=
  List.mem_filter.mpr ⟨Peak.unlisted m o v,decide_eq_true u⟩

theorem activeAll (s : Outer gs) (size : (Ten.active gs).length = (close gs).length) :
    close gs ⊆ Ten.active gs := by
  have sub : Ten.active gs ⊆ close gs := fun _ m =>
    List.mem_filter.mpr ⟨(List.mem_filter.mp m).1,decide_eq_true (four m)⟩
  intro x m
  apply Classical.byContradiction;intro no
  have r := subLen (xs:=x :: Ten.active gs) (List.nodup_cons.mpr ⟨no,(aND s.c.fr).filter _⟩)
    (List.cons_subset.mpr ⟨m,sub⟩)
  rw [List.length_cons] at r
  omega

theorem onlySmall (s : Outer gs) (a : h ∈ shadow gs) (b : y ∈ helpers true gs)
    (d : h ≠ y) (k : A gs + K gs < 4) : 2 ≤ rCount true gs y := by
  have p := (chargeBoth s (List.mem_filter.mp a).1 b d).2
  simp only [amt,basic,rZero a] at p
  split at p <;> split at p <;> omega

theorem localSide (s : Outer gs) (p : (eqn g).Perm [h,y,e])
    (mh : h ∈ shadow gs) (my : y ∈ wires gs) (oy : oddMask y = true)
    (me : e ∈ wires gs) (oe : oddMask e = false) (ne : Near e 4)
    (ny : Near y 3) : chargeOf g = 0 := by
  apply Classical.byContradiction;intro n
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (hasPatch s mh).1
  obtain ⟨nx,a,ma,ha,sa⟩ := patchInfo m
  have w := eqn_xor p
  have k : a ^^^ y = x ^^^ e := by bv_decide
  have t : Near (x ^^^ e) 4 := k ▸ (atom ma).add ny
  have v := smallLaw (atom ma) ny t (by decide) (by decide) (by decide) (by decide) k
  have d : debt x e = chargeOf g := by
    rw [debt,← v,chargeForm p,sa];ac_rfl
  have nz : debt x e ≠ 0 := d.symm ▸ n
  have ze := onClose me oe ne (noShort nx t nz)
  have zx := patchClose _ _ m
  have cut := singleCut (gs:=gs) (shortND s) shortInfo zx ze (fun _ => nz)
  rcases ((costs s).big cut).2.2.2 with big|⟨size,small⟩
  · have l := pathCost s.c.ok.1 s.c.fr big zx ze t nz
    have u := (costs s).upper
    unfold lossQ at u;omega
  have by' : y ∉ core true := fun u => n
    (quiet p (nearFive s mh) (atom u) ne (by decide) (by decide) (by decide) (by decide))
  have hy : h ≠ y := by
    intro r
    have u : e = 0 := by bv_decide
    have t : Near e 2 := u.symm ▸ nearZero
    exact noShort nx (k ▸ (atom ma).add ny) nz t
  have i := oddIn my oy by'
  obtain ⟨ry,sy⟩ := repeated s.c.ok.1 s.c.fr i (onlySmall s mh i hy small)
  obtain ⟨u,ru,b,mb,eb,sb⟩ := decompose s.c.ok.1 s.c.fr (activeAll s size zx)
  obtain ⟨j,rj,c,mc,ec,sc⟩ := decompose s.c.ok.1 s.c.fr (activeAll s size ze)
  have z := vanish ma mb mc ry ru rj (by bv_decide)
  rw [chargeForm p,sa,sy,sb,sc] at n
  bv_decide

theorem localOdds (s : Outer gs) (mg : g ∈ gs) (p : (eqn g).Perm [x,y,e])
    (ox : oddMask x = true) (oy : oddMask y = true) (oe : oddMask e = false)
    (ne : Near e 4) : chargeOf g = 0 := by
  have inc := allWires s.c.ok.1 mg
  have mx := inc (p.mem_iff.mpr (by simp : x ∈ [x,y,e]))
  have my := inc (p.mem_iff.mpr (by simp : y ∈ [x,y,e]))
  have me := inc (p.mem_iff.mpr (by simp : e ∈ [x,y,e]))
  rcases oddCase mx ox with a|a <;> rcases oddCase my oy with b|b
  · exact quiet p a b ne (by decide) (by decide) (by decide) (by decide)
  · exact localSide s (p.trans (.swap _ _ _)) b mx ox me oe ne a
  · exact localSide s p a my oy me oe ne b
  have eq := eqn_xor p
  have t : x ^^^ y = e := by bv_decide
  have r := shadowSync s a b (t.symm ▸ ne)
  rw [debt,t] at r
  rw [chargeForm p];bv_decide

theorem localEvens (s : Outer gs) (mg : g ∈ gs) (p : (eqn g).Perm [x,y,z])
    (ox : oddMask x = false) (oy : oddMask y = false) (oz : oddMask z = false)
    (u : Near x 4) (r : Near y 4) (t : Near z 4) : chargeOf g = 0 := by
  apply Classical.byContradiction;intro n
  have inc := allWires s.c.ok.1 mg
  have i := onClose (inc (p.mem_iff.mpr (by simp))) ox u (fun k =>
    n (quiet p k r t (by decide) (by decide) (by decide) (by decide)))
  have j := onClose (inc (p.mem_iff.mpr (by simp))) oy r (fun k =>
    n (quiet p u k t (by decide) (by decide) (by decide) (by decide)))
  have l := onClose (inc (p.mem_iff.mpr (by simp))) oz t (fun k =>
    n (quiet p u r k (by decide) (by decide) (by decide) (by decide)))
  have e := eqn_xor p
  rw [chargeForm p] at n
  have xy : debt x y ≠ 0 := by rw [debt,show x ^^^ y = z by bv_decide];bv_decide
  have xz : debt x z ≠ 0 := by rw [debt,show x ^^^ z = y by bv_decide];exact n
  have yz : debt y z ≠ 0 := by rw [debt,← e];bv_decide
  have b := threeSpread (gs:=gs) (shortND s) shortInfo i j l xy xz yz
  have hi := (costs s).upper
  have lo := (costs s).low
  have q := ((costs s).big (by unfold lossQ;unfold lossQ at hi;omega)).1
  unfold lossQ at hi;omega
end
#print axioms MC.Island.localOdds
end MC.Island
