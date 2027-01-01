import SecondSpare
import OpposingBands
import Only023
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim TwoGap Triple LastPressure

theorem missingExit (p : Routes.Valid F) (c : Clean F [5,6,7]) (l : (spare F).length = 0)
    (m : a ∈ primary (col 2)) (h : hole F a) :
    ∃ t g, (2,g) ∈ collide F 2 t ∧ a = val g := by
  obtain ⟨g,k,rfl⟩ := hasGate p m
  have mk : 2 ∈ usesAt F g := by
    have z := charged (F:=F) (g:=g) (by decide : 2 ∈ positions) (Routes.selected m)
    have d : val g ∉ stage F := by
      intro b
      have p1 : (primary (col 2)).all (fun x => x &&& stripe 1 != 0 && x &&& stripe 1 != x) := by native_decide
      obtain ⟨r,s⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp p1 _ m)
      exact (bne_iff_ne.mp s) (Six.localPure p b 1 (by decide) (bne_iff_ne.mp r))
    simpa [place,show ¬dropHigh 2 by decide] using z d
  have fit (x : Mask) (a : x ∈ wires F) (b : seeAt 2 x = x) : fits F x := by
    have q : Triple.quiet x := by
      unfold seeAt at b;rw [show Lens.window 2 = 0x06060606 by decide] at b
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',act,bne_eq_false_iff_eq,beq_iff_eq];unfold Triple.high stripe;bv_decide
    rcases fitsOrSpare p c a q with u | ⟨j,t,_⟩
    · exact u
    have := List.length_pos_of_mem t
    omega
  obtain ⟨e,f⟩ := Flow.parents p k
  obtain ⟨u,v⟩ := Core.inputsNonzero p.ok.1 p.fr k
  have nx : seeAt 2 g.1 ≠ g.1 := by
    intro r
    have b : seeAt 2 (val g) = val g := Lens.dest (by decide) m
    have s : seeAt 2 g.2 = g.2 := by unfold seeAt val at *;bv_decide
    exact needOne m rfl u v h (fit _ e r) (fit _ f s)
  obtain ⟨t,j,o⟩ := Lens.getBit nx
  have b := Lens.offTarget (by decide) j m
  have d : g.2.getLsbD t := by simp [val,BitVec.getLsbD_xor,o] at b;exact b
  exact ⟨t,g,List.mem_filter.mpr ⟨localMem.mpr ⟨k,mk,show block 2 = 2 by decide,j⟩,Bool.and_eq_true_iff.mpr ⟨o,d⟩⟩,rfl⟩

theorem mustBranch (p : Valid F) (c : Clean F [5,6,7]) (l : (spare F).length = 0)
    (m : 2 ∈ affected F) (v : Joint.paid F 1 ≤ 2) : 2 ∈ branchBlocks F := by
  apply List.mem_filter.mpr;refine ⟨m,decide_eq_true ?_⟩
  by_cases s : Single F (atBlock 2)
  · right
    apply Classical.byContradiction;intro q
    obtain ⟨T,i,j,u,k,w⟩ := s
    obtain ⟨a,b⟩ := singleExit p w q
    obtain ⟨x,mx,y,my,ne,hx,hy,_⟩ := twoHoles p v
    obtain ⟨t,g,d,rfl⟩ := missingExit p c l mx hx
    obtain ⟨r,h,e,rfl⟩ := missingExit p c l my hy
    have z := b.2.2.2.2.2.2.2
    exact ne (congrArg val (Prod.mk.inj ((z _ _ d).trans (z _ _ e).symm)).2)
  exact .inl s
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
