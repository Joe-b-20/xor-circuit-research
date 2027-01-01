import Projected
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 4500000
set_option maxRecDepth 7000
variable {t : Bool} {gs : List Gate} {h b e : Mask}

theorem projAdd (t : Bool) (x y : Mask) :
    project t (x ^^^ y) = project t x ^^^ project t y := by
  cases t <;> simp [project] <;> bv_decide

theorem firstDiff {v : Mask} {Q : Word} (m : v ∈ Q) :
    (v ^^^ Q.headD 0) = 0 ∨ v ^^^ Q.headD 0 ∈ Q.tail.map (Q.headD 0 ^^^ ·) := by
  cases Q with
  | nil => contradiction
  | cons x Q =>
    rcases List.mem_cons.mp m with rfl|m
    · exact .inl BitVec.xor_self
    exact .inr (List.mem_map.mpr ⟨v,m,BitVec.xor_comm _ _⟩)

theorem listedPair (m : e ∈ listed t gs) : e ∈ pairs (core t) := by
  obtain ⟨x,hx,y,hy,rfl,_⟩ := listedRep m
  exact in_pairs hx hy

theorem inEvens (wf : wellFormed gs) (m : e ∈ listed t gs) : e ∈ evens gs := by
  obtain ⟨_,_,_,_,_,g,mg,p⟩ := listedRep m
  exact evenMem t (allWires wf mg (p.mem_iff.mpr (by simp))) (listedEven m)

theorem anchorColor (ha : h ∈ anchors t gs) (mb : b ∈ core t) (eq : h = b ^^^ e) :
    project t (lab t h ^^^ lab t b) ∈ colors t e := by
  have r : 0 < (repLinks t gs h).length := of_decide_eq_true (List.mem_filter.mp ha).2
  obtain ⟨d,md⟩ := List.exists_mem_of_length_pos r
  obtain ⟨i,a,ma,g,_,p⟩ := linkMem.mp md
  have hd := listedPair i
  have v := eqn_xor p
  have same : e = b ^^^ a ^^^ d := by bv_decide
  have law : lab t h ^^^ lab t b = lab t (b ^^^ a) ^^^ lab t d := by
    have le := (facts t).2.2.2.2
    rw [v,(le b mb).1 a ma,(le a ma).2 d hd];bv_decide
  rw [same,law]
  exact mem_distinct.mpr (List.mem_map.mpr ⟨_,Mark.locate t (in_pairs mb ma) hd,rfl⟩)

theorem fundedEdge (hb : (h ∈ core t ∧ e ∈ listed t gs) ∨ h ∈ anchors t gs)
    (mb : b ∈ core t) (me : e ∈ evens gs) (eq : h = b ^^^ e) :
    xx ([h,b,e].map (paint t gs)) ∈ sums ((absent t gs).flatMap (bill t)) := by
  have oe : oddMask e = false := Bool.not_eq_true' _ |>.mp (List.mem_filter.mp me).2
  have oh : oddMask h = true := by rw [eq,odd_additive _ _,boundary_odd _ _ mb,oe];rfl
  simp only [xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,BitVec.xor_zero,
    oddPaint t gs oh,oddPaint t gs (boundary_odd t _ mb)]
  rw [← BitVec.xor_assoc,← projAdd,paint]
  by_cases i : e ∈ listed t gs
  · have na : e ∉ absent t gs := by simp [absent,i]
    rw [if_neg na,eq,((facts t).2.2.2.2 _ mb).2 _ (listedPair i)]
    rw [show lab t b ^^^ lab t e ^^^ lab t b = lab t e by bv_decide,BitVec.xor_self]
    exact zero _
  have a := hb.resolve_left (fun p => i p.2)
  have ma : e ∈ absent t gs := List.mem_filter.mpr ⟨me,by simp [i]⟩
  rw [if_pos ma]
  rcases firstDiff (anchorColor a mb eq) with z|z
  · rw [z];exact zero _
  exact memberSum (List.mem_flatMap.mpr ⟨e,ma,z⟩)

noncomputable section
def extend (t : Bool) (gs : List Gate) := core t ++ evens gs ++ anchors t gs
def colClaim (t : Bool) (gs : List Gate) (g : Gate) : Mask × Mask :=
  (xx ((eqn g).filter (anchors t gs).contains), xx ((eqn g).filter (evens gs).contains))
def recordList (t : Bool) (gs : List Gate) :=
  (gs.filter (projected t gs (extend t gs))).map (colClaim t gs)

theorem recorded {g : Gate} (m : g ∈ gs) (p : (eqn g).Perm [h,b,e])
    (hb : (h ∈ core t ∧ e ∈ listed t gs) ∨ h ∈ anchors t gs)
    (mb : b ∈ core t) (me : e ∈ evens gs) :
    ((if h ∈ anchors t gs then h else 0),e) ∈ recordList t gs := by
  have k : h = b ^^^ e := eqn_xor p
  have oe : oddMask e = false := Bool.not_eq_true' _ |>.mp (List.mem_filter.mp me).2
  have oh : oddMask h = true := by rw [k,odd_additive _ _,boundary_odd _ _ mb,oe];rfl
  have nl (x : Mask) (o : oddMask x = true) : x ∉ evens gs := by simp [evens,o]
  have na : b ∉ anchors t gs := fun i => (helperOk (List.mem_filter.mp i).1).1 mb
  have ne : e ∉ anchors t gs := by
    intro i
    have := (helperOk (List.mem_filter.mp i).1).2
    simp [oe] at this
  refine List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,?_⟩,?_⟩
  · apply (Bool.and_eq_true _ _).mpr
    constructor
    · apply List.all_eq_true.mpr
      intro w mw
      apply List.contains_iff_mem.mpr
      rcases List.mem_cons.mp (p.mem_iff.mp mw) with rfl | i
      · simp [extend];exact hb.imp And.left Or.inr
      rcases List.mem_cons.mp i with rfl|i
      · simp [extend,mb]
      rw [List.mem_singleton.mp i];simp [extend,me]
    apply List.contains_iff_mem.mpr
    rw [xx_perm (p.map (paint t gs))]
    exact fundedEdge hb mb me k
  · unfold colClaim
    rw [xx_perm (p.filter _),xx_perm (p.filter _)]
    by_cases hh : h ∈ anchors t gs <;>
      simp [xx,hh,na,ne,me,nl h oh,nl b (boundary_odd t _ mb)]
end
end MC.Reverse
