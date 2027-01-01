import RepeatColors
import Saturation
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h b e : Mask}

/-- Retain exactly those missing labels with some repeated helper. -/
def engaged (t : Bool) (gs : List Gate) (Q : Word) :=
  Q.filter fun e => decide (neighbors t gs e ≠ [])
def focused (t : Bool) (gs : List Gate) :=
  core t ++ (listed t gs ++ engaged t gs (absent t gs)) ++ anchors t gs
def colorAt (t : Bool) (gs : List Gate) (x : Mask) :=
  if x ∈ absent t gs then (markIndex (markPairs t))[x]?.getD 0 else lab t x
def focusBook (t : Bool) (gs : List Gate) :=
  (gs.filter (respected (colorAt t gs) (focused t gs))).map (colClaim t gs)
def extraLinks (t : Bool) (gs : List Gate) (h : Mask) :=
  if 2 ≤ rCount t gs h then missLinks t gs h else []
def focusClaims (t : Bool) (gs : List Gate) (H : Word) :=
  H.flatMap fun h => (repLinks t gs h ++ extraLinks t gs h).map fun e => (h,e)
def reuse (r u : Nat) : Int := if 2 ≤ r then ↑u else 0

theorem oddColor (t : Bool) (gs : List Gate) (p : oddMask h = true) :
    colorAt t gs h = lab t h := by
  have n : h ∉ absent t gs := fun i => by have := (unlisted i).1;rw [p] at this;contradiction
  exact if_neg n

theorem focusEntry {g : Gate} (m : g ∈ gs) (p : (eqn g).Perm [h,b,e])
    (hb : h ∈ core t ∨ h ∈ anchors t gs) (mb : b ∈ core t) (me : e ∈ evens gs)
    (vis : e ∈ listed t gs ++ engaged t gs (absent t gs))
    (law : colorAt t gs e = lab t h ^^^ lab t b) :
    ((if h ∈ anchors t gs then h else 0),e) ∈ focusBook t gs := by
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
      · exact List.mem_append.mpr (hb.imp_left fun a => List.mem_append.mpr (.inl a))
      rcases List.mem_cons.mp i with rfl|i
      · simp [focused,mb]
      rw [List.mem_singleton.mp i]
      exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr vis)))
    apply beq_iff_eq.mpr
    rw [xx_perm (p.map (colorAt t gs))]
    simp only [xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,BitVec.xor_zero,
      oddColor t gs oh,oddColor t gs (boundary_odd _ _ mb),law]
    bv_decide
  · unfold colClaim
    rw [xx_perm (p.filter _),xx_perm (p.filter _)]
    by_cases hh : h ∈ anchors t gs <;>
      simp [xx,hh,na,ne,me,nl h oh,nl b (boundary_odd t _ mb)]

theorem focusListed (wf : wellFormed gs) {g : Gate} (m : g ∈ gs) (p : (eqn g).Perm [h,b,e])
    (hb : h ∈ core t ∨ h ∈ anchors t gs) (mb : b ∈ core t) (me : e ∈ listed t gs) :
    ((if h ∈ anchors t gs then h else 0),e) ∈ focusBook t gs := by
  apply focusEntry m p hb mb (inEvens wf me) (List.mem_append.mpr (.inl me))
  have n : e ∉ absent t gs := fun i => (unlisted i).2 me
  rw [colorAt,if_neg n,eqn_xor p,((facts t).2.2.2.2 _ mb).2 _ (listedPair me)]
  bv_decide

theorem focusUnlisted (wf : wellFormed gs) (fr : Fresh gs)
    (mh : h ∈ helpers t gs) (u : e ∈ extraLinks t gs h) : (h,e) ∈ focusBook t gs := by
  unfold extraLinks at u
  split at u
  · rename_i r
    obtain ⟨a,w⟩ := linkMem.mp u
    have i : h ∈ neighbors t gs e := List.mem_filter.mpr ⟨mh,decide_eq_true ⟨r,w⟩⟩
    have ha : h ∈ anchors t gs := List.mem_filter.mpr ⟨mh,decide_eq_true (by omega)⟩
    have vis : e ∈ engaged t gs (absent t gs) :=
      List.mem_filter.mpr ⟨a,decide_eq_true (List.ne_nil_of_mem i)⟩
    obtain ⟨b,mb,g,mg,p⟩ := w
    have eq : e = h ^^^ b := by have := eqn_xor p;bv_decide
    have law : colorAt t gs e = lab t h ^^^ lab t b := by
      rw [colorAt,if_pos a,eq];exact repeatValue wf fr mh r mb
    simpa only [if_pos ha] using focusEntry mg p (.inr ha) mb (List.mem_filter.mp a).1
      (List.mem_append.mpr (.inr vis)) law
  contradiction
end
end MC.Reverse
