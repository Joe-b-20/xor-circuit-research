import PortalsFork
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}

theorem quiet (p : Valid F) (m : a ∈ arrivals F r)
    (z : (signal F a).getLsbD c.t = false) :
    (a.2.1 ∈ stage F ∧ a.2.1.getLsbD c.t = false ∧ image c a.1 a.2.1 = 0) ∨
    (a.2.2 ∈ stage F ∧ a.2.2.getLsbD c.t = false ∧ image c a.1 a.2.2 = 0) := by
  obtain ⟨h,u,o,v⟩ := arrival.mp m
  obtain ⟨t,w⟩ := bitOf v
  obtain ⟨_,_,d,y⟩ := (portBit p h u).mp w
  have aux (x : Mask) (k : x ∈ stage F) (l : x.getLsbD t)
      (e : x = a.2.1 ∨ x = a.2.2) : x.getLsbD c.t = false ∧ image c a.1 x = 0 := by
    have b : seeAt a.1 x = 0 := Classical.byContradiction fun n =>
      Trail.visible (Lens.intact (List.mem_filter.mp u).1 ((stageInfo p.fr).2.2.1 _ k) n) l d
    have s : x.getLsbD c.t = false := by
      apply Bool.eq_false_iff.mpr;intro g
      have d1 : awayAt a.1 c.t := by
        have := congrArg (fun y : Mask => y.getLsbD c.t) b
        simpa [awayAt,seeAt,g] using this
      have a1 : (signal F a).getLsbD c.t := by
        apply (portBit p h u).mpr
        refine ⟨h,u,d1,?_⟩
        rcases e with rfl|rfl
        · exact .inl ⟨k,g⟩
        exact .inr ⟨k,g⟩
      rw [z] at a1;contradiction
    exact ⟨s,by simp [Trail.image,Flow.shift,Flow.rest,b,s]⟩
  rcases y with ⟨k,l⟩|⟨k,l⟩
  · exact .inl ⟨k,aux _ k l (.inl rfl)⟩
  exact .inr ⟨k,aux _ k l (.inr rfl)⟩

theorem zeroTip (q : Good F c) (s : Sends F c.t (tip c) a) :
    image c a.1 (val c.v) = 0 := by
  have w : place F (val c.v) a.1 = c.i := s.2.2.2.2
  have e := placedView (val c.v) (nonstage q.mark.2.1) a.1;rw [w] at e
  have k := blockPlace F (val c.v) a.1;rw [w] at k
  have h : (rest a.1 (val c.v)).getLsbD c.t := restBit.mpr ⟨s.2.2.1,q.mark.2.2.2⟩
  rw [Trail.image,Flow.shift,if_pos h,Trail.offset,if_pos k.symm,Trail.key,e];simp

theorem childFacts (q : Good F c) (m : a ∈ arrivals F r)
    (z : (signal F a).getLsbD c.t = false) (s : Sends F c.t (tip c) a) :
    Mark F c.t a ∧ image c a.1 (val a.2) = 0 ∧ (val a.2 ^^^ val c.v) ∈ stage F := by
  have y := zeroTip q s
  have k : Child c.v a.2 := s.2.2.2.1
  have n : val c.v ∉ stage F := nonstage q.mark.2.1
  have b : (val c.v).getLsbD c.t := q.mark.2.2.2
  have v : image c a.1 (val a.2) = image c a.1 a.2.1 ^^^ image c a.1 a.2.2 := shiftXor _ _ _ _
  have l : ∃ x ∈ stage F, x.getLsbD c.t = false ∧ val a.2 = x ^^^ val c.v ∧
      image c a.1 (val a.2) = 0 := by
    rcases quiet (c:=c) q.ok m z with ⟨u,h,p⟩|⟨u,h,p⟩ <;> rcases k with k|k
    · exact (n (k.symm ▸ u)).elim
    · exact ⟨_,u,h,by rw [k];rfl,by rw [v,←k,p,y];simp⟩
    · exact ⟨_,u,h,by rw [k];exact BitVec.xor_comm _ _,by rw [v,←k,p,y];simp⟩
    exact (n (k.symm ▸ u)).elim
  obtain ⟨x,u,h,k,y⟩ := l
  exact ⟨⟨s.1,s.2.1,s.2.2.1,by simp [k,h,b]⟩,y,by rw [show val a.2 ^^^ val c.v = x from by bv_decide];exact u⟩

end
end MC.Cut.Strip.Portals
