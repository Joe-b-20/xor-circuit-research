import BridgeThree
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak
set_option maxHeartbeats 3800000
variable {gs : List Gate} {h : Mask} {t : Bool}

/-- Zero wires are allowed in the model. A shortest run has no zero gate. -/
theorem nonzero (ok : Run t gs) (least : Least gs.length) :
    ∀ g ∈ gs, val g ≠ 0 := by
  let keep := fun g : Gate => val g != 0
  have f : Fresh gs := freshLeast ok least
  have preserve (G : List Gate) (x) (i : x ∈ wires G) (n : x ≠ 0) : x ∈ wires (G.filter keep) := by
    rcases List.mem_append.mp i with a|a
    · obtain ⟨g,u,rfl⟩ := List.mem_map.mp a
      exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨g,List.mem_filter.mpr ⟨u,by simpa [keep] using n⟩,rfl⟩))
    exact List.mem_append.mpr (.inr a)
  have aux (G : List Gate) (wf : wellFormed G) (fr : Fresh G) :
      wellFormed (G.filter keep) := by
    induction G with
    | nil => rfl
    | cons g G ih =>
      obtain ⟨⟨a,c⟩,w⟩ := wf_cons.mp wf
      have l : g.1 ≠ 0 := fun e => fr.1 (by simpa [val,e] using c)
      have r : g.2 ≠ 0 := fun e => fr.1 (by simpa [val,e] using a)
      rw [List.filter_cons]
      split
      · exact wf_cons.mpr ⟨⟨preserve G _ a l,preserve G _ c r⟩,ih w fr.2⟩
      exact ih w fr.2
  have w := aux gs ok.1 f
  have u := least t (gs.filter keep) ⟨w,fun x i => preserve gs x (ok.2 i) (by
    intro k;have := boundary_odd t x i;rw [k] at this;exact absurd this (by decide +kernel))⟩
  have eq := List.Sublist.eq_of_length_le (List.filter_sublist (p:=keep) (l:=gs)) u
  intro g i
  have j : g ∈ gs.filter keep := eq.symm ▸ i
  simpa [keep] using (List.mem_filter.mp j).2

theorem chargedDegree (wf : wellFormed gs) (fr : Fresh gs)
    (nz : ∀ g ∈ gs, val g ≠ 0)
    (L : Word) (cover : ∀ g ∈ gs, h ∈ eqn g → Short.charge (core t) oddMask g = 0 →
      ∃ b ∈ core t, ∃ e ∈ L, oddMask e = false ∧ (eqn g).Perm [h,b,e]) :
    degreeAt gs h ≤ L.length + hh (core t) oddMask gs := by
  induction gs generalizing L with
  | nil => simp [degreeAt,hh]
  | cons g gs ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    specialize ih w fr.2 (fun _ m => nz _ (List.mem_cons_of_mem _ m))
    rw [show degreeAt (g::gs) h = (eqn g).count h + degreeAt gs h by
      simp [degreeAt], show hh (core t) oddMask (g::gs) =
        Short.charge (core t) oddMask g + hh (core t) oddMask gs by simp [hh]]
    have bound : (eqn g).count h ≤ 1 := by
      have a : g.1 ≠ val g := fun e => fr.1 (e ▸ l)
      have c : g.2 ≠ val g := fun e => fr.1 (e ▸ r)
      have d : g.1 ≠ g.2 := fun e => nz g List.mem_cons_self (by simp [val,e])
      have n : (eqn g).Nodup := by simp [eqn,a,c,d]
      exact List.nodup_iff_count.mp n h
    have base := ih L (fun k i => cover k (List.mem_cons_of_mem _ i))
    by_cases j : h ∈ eqn g
    · by_cases z : Short.charge (core t) oddMask g = 0
      · obtain ⟨b,_,e,me,_,p⟩ := cover _ List.mem_cons_self j z
        have v := ih (L.erase e) (by
          intro k i u q
          obtain ⟨d,md,f,mf,of',s⟩ := cover k (List.mem_cons_of_mem _ i) u q
          refine ⟨d,md,f,(List.mem_erase_of_ne ?_).mpr mf,of',s⟩
          rintro rfl
          have same := (eqn_xor p).symm.trans (eqn_xor s)
          have bc : b = d := by bv_decide
          rw [bc] at p
          exact fr.1 (allWires w i (s.mem_iff.mpr (p.mem_iff.mp (by simp [eqn])))))
        rw [List.length_erase_of_mem me] at v
        have := List.length_pos_of_mem me
        omega
      omega
    rw [List.count_eq_zero_of_not_mem j];omega

theorem degreeFloor (ok : Run t gs) (least : Least gs.length) (use : NoLeaf t gs)
    (m : h ∈ helpers t gs) :
    3 ≤ (rCount t gs h : Int) + uCount t gs h + HH t gs := by
  obtain ⟨hb,oh⟩ := helperOk m
  have min := use h (List.mem_filter.mp m).1 hb
  have existsGate : h ∈ gs.map val := (List.mem_filter.mp (List.mem_filter.mp m).1).1
  have max := chargedDegree ok.1 (freshLeast ok least) (nonzero ok least)
      (repLinks t gs h ++ missLinks t gs h) (by
    intro g i j c
    obtain ⟨b,mb,e,o,p⟩ := Lane.boundaryMate hb oh c j
    have ev := evenMem t (allWires ok.1 i (p.mem_iff.mpr (by simp))) o
    have touch : Touch gs (core t) h e := ⟨b,mb,g,i,p⟩
    refine ⟨b,mb,e,List.mem_append.mpr ?_,o,p⟩
    by_cases l : e ∈ listed t gs
    · exact .inl (linkMem.mpr ⟨l,touch⟩)
    exact .inr (linkMem.mpr ⟨List.mem_filter.mpr ⟨ev,by simp [l]⟩,touch⟩))
  rw [Matching.byRole,List.length_append] at max
  have := List.count_pos_iff.mpr existsGate
  unfold rCount uCount HH;omega
#print axioms MC.Bridge.degreeFloor
end MC.Bridge
