import SideUse
import SpecialCost
import SideTerminal
import SideCheck

namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000

variable {F : List Gate} {x : Mask} {g : Gate}

/-- Before any live gate, the two views either represent an input, or
    show the same stripe-7 value with zeros in the low positions. -/
def view2 (x : Mask) := (face 0 x,face 3 x)
def raw := inputs.map view2 ++ (List.range 16).map fun a =>
    let b := BitVec.ofNat 4 a ++ (0 : Nib)
    (b,b)

private theorem ready (n : ¬act x) : view2 x ∈ raw := by
  have z : x &&& (stripe 0 ||| stripe 3) = 0 := by simpa [act] using n
  have b : nib 0 x = 0 ∧ nib 3 x = 0 := by unfold stripe nib at *; bv_decide
  rw [view2,face,face,b.1,b.2]
  exact (show ∀ i : Nib, (i ++ (0:Nib),i ++ (0:Nib)) ∈ raw by native_decide) _

def firstPattern (v w : BitVec 8 × BitVec 8) :=
  let a := v.1 ^^^ w.1
  let b := v.2 ^^^ w.2
  (!MC.Side.targets.contains a && !MC.Side.targets.contains b) &&
    (MC.Side.base.contains a || MC.Side.base.contains b)

private theorem first : raw.all (fun v => raw.all (firstPattern v)) = true := by native_decide

private theorem openGate (l : view2 g.1 ∈ raw) (r : view2 g.2 ∈ raw) :
    ¬terminal g ∧ (¬aux 0 g ∨ ¬aux 3 g) := by
  have k := List.all_eq_true.mp (List.all_eq_true.mp first _ l) _ r
  simp only [firstPattern,view2,←faceVal,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true'] at k
  obtain ⟨⟨a,b⟩,u⟩ := k
  constructor
  · unfold terminal;rw [a,b];simp
  rcases u with h|h
  · left; have := List.contains_iff_mem.mp h; simp [aux,this]
  right; have := List.contains_iff_mem.mp h; simp [aux,this]

theorem opening (p : Valid F) :
    ∃ g ∈ F, live g ∧ ¬terminal g ∧ (¬aux 0 g ∨ ¬aux 3 g) := by
  apply Classical.byContradiction;intro no
  have prior : ∀ x ∈ wires F, view2 x ∈ raw := by
    intro x m
    apply ancestors (P := fun y => view2 y ∈ raw) p.ok.1 _ _ m
    · intro y a _
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem a))
    intro g h l r
    by_cases u : act (val g)
    · by_cases a : quiet g.1
      · rw [view2,faceVal,faceVal,faceQuiet (Or.inl rfl) a,faceQuiet (Or.inr rfl) a]
        simpa [view2] using r
      by_cases b : quiet g.2
      · rw [view2,faceVal,faceVal,faceQuiet (Or.inl rfl) b,faceQuiet (Or.inr rfl) b]
        simpa [view2] using l
      exact False.elim (no ⟨g,h,by simp [live,feed,u,a,b],openGate l r⟩)
    exact ready u
  have m := prior (row 0) (p.ok.2 (row 0) (by native_decide))
  exact (by native_decide : view2 (row 0) ∉ raw) m

theorem disjoint (i : Nat) (s : i = 0 ∨ i = 3) (a : terminal g) : ¬aux i g := by
  obtain ⟨_,q⟩ := Bool.and_eq_true_iff.mp a
  have w : face i (val g) ∈ MC.Side.base ++ MC.Side.targets := by
    rcases Bool.or_eq_true_iff.mp q with l|r
    · obtain ⟨z,m⟩ := Bool.and_eq_true_iff.mp l
      rcases s with rfl|rfl
      · exact List.mem_append.mpr (.inr (List.contains_iff_mem.mp m))
      apply List.mem_append.mpr;left
      rw [face,beq_iff_eq.mp z]
      exact (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
    obtain ⟨z,m⟩ := Bool.and_eq_true_iff.mp r
    rcases s with rfl|rfl
    · apply List.mem_append.mpr;left
      rw [face,beq_iff_eq.mp z]
      exact (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
    exact List.mem_append.mpr (.inr (List.contains_iff_mem.mp m))
  unfold aux;rw [List.contains_iff_mem.mpr w];simp

theorem joint (p : Valid F) : 22 ≤ (F.filter live).length := by
  obtain ⟨g,m,u,v,k⟩ := opening p
  obtain ⟨i,s,d⟩ : ∃ i, (i = 0 ∨ i = 3) ∧ ¬aux i g :=
    k.elim (fun h => ⟨0,.inl rfl,h⟩) (fun h => ⟨3,.inr rfl,h⟩)
  let extra := fun e => live e && !terminal e && !aux i e
  have l : 0 < (F.filter extra).length :=
    List.length_pos_of_mem (a:=g) (List.mem_filter.mpr ⟨m,by simp [extra,u,v,d]⟩)
  have b : ∀ G : List Gate, (G.filter terminal).length + (G.filter (aux i)).length +
      (G.filter extra).length ≤ (G.filter live).length := by
    intro G
    induction G with
    | nil => simp
    | cons e G ih =>
      have x : terminal e → live e := fun h => (Bool.and_eq_true_iff.mp h).1
      have y : aux i e → live e := fun h => (Bool.and_eq_true_iff.mp h).1
      have z : extra e → live e ∧ ¬terminal e ∧ ¬aux i e := by
        simp [extra,and_assoc]
      have r : terminal e → ¬aux i e := disjoint i s
      rw [List.filter_cons,List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have := b F;have := sixteen p;have := five p s MC.Side.lower
  omega
theorem onlySpecial (p : Valid F) (h : Lens.affected F ⊆ [0,3]) : 77 ≤ F.length := by
  have := charge p h; have := joint p; have := eleven p; omega
#print axioms onlySpecial
#print axioms joint
end MC.Cut.Strip.Fold.Triad.Triple
