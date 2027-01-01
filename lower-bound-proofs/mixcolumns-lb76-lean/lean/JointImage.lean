import JointMark
namespace MC.Cut.Strip.Joint
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {tag : Gate → Mask} {g : Gate} {x : Mask} {i j : Nat}
def image (x : Mask) := (if x.getLsbD 3 then 1 else 0) ^^^
    (if x.getLsbD 11 then 256 else 0) ^^^ (if x.getLsbD 19 then 65536 else 0) ^^^
    (if x.getLsbD 27 then 16777216 else 0) ^^^ (x &&& stripe 7)
theorem imageXor (x y : Mask) : image (x ^^^ y) = image x ^^^ image y := by
  unfold image stripe;bv_decide
theorem imageLow (x : Mask) : low (image x) ≠ 0 ↔ x &&& stripe 3 ≠ 0 := by
  unfold low image stripe;bv_decide

def work (F : List Gate) (tag : Gate → Mask) (g : Gate) :=
  mark F tag 3 (val g) && image g.1 != 0 && image g.2 != 0 && val g &&& stripe 3 != 0
def incoming (g : Gate) := (if image g.1 == 0 then g.1 else g.2) &&& stripe 2
def mix (F : List Gate) (tag : Gate → Mask) (g : Gate) :=
  mark F tag 3 (val g) && image (val g) != 0 &&
    (image g.1 == 0 || image g.2 == 0) && incoming g != 0

theorem replay (p : Forward F (F.map tag)) (c : Quiet F tag 3) (sub : G ⊆ F) (w : wellFormed G) :
    ∃ A : List Gate, wellFormed A ∧ Fresh A ∧
      (∀ x ∈ wires G, mark F tag 3 x → image x ≠ 0 → image x ∈ wires A) ∧
      (A.filter (fun g => low (val g) != 0)).length ≤ (G.filter (work F tag)).length := by
  induction G with
  | nil =>
    have a : inputs.all (fun x => image x == 0 || inputs.contains (image x)) := by native_decide
    refine ⟨[],rfl,True.intro,fun x m _ l => ?_,by simp⟩
    exact List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp a x m)).resolve_left
      fun y => l (beq_iff_eq.mp y))
  | cons g G ih =>
    obtain ⟨a,u⟩ := List.cons_subset.mp sub
    obtain ⟨⟨l,r⟩,q⟩ := wf_cons.mp w
    obtain ⟨A,b,d,e,k⟩ := ih u q
    by_cases h : mark F tag 3 (val g) ∧ image (val g) ≠ 0 ∧ image (val g) ∉ wires A
    · obtain ⟨t,y,z⟩ := h
      obtain ⟨m,n⟩ := parents p c (by decide) a t
      have v : image (val g) = image g.1 ^^^ image g.2 := imageXor _ _
      have v1 : image g.1 ≠ 0 := by
        intro f;rw [v,f] at y z;simp at y z;exact z (e _ r n y)
      have v2 : image g.2 ≠ 0 := by
        intro f;rw [v,f] at y z;simp at y z;exact z (e _ l m y)
      let j : Gate := (image g.1,image g.2)
      have o : val j = image (val g) := v.symm
      refine ⟨j::A,wf_cons.mpr ⟨⟨e _ l m v1,e _ r n v2⟩,b⟩,⟨by rw [o];exact z,d⟩,?_,?_⟩
      · intro x h k i
        rw [wires_cons,o]
        rcases List.mem_cons.mp h with rfl|h
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (e _ h k i)
      rw [List.filter_cons,List.filter_cons,o]
      have u1 : (low (image (val g)) != 0) = work F tag g := by
        apply Bool.eq_iff_iff.mpr
        simp only [work,Bool.and_eq_true,bne_iff_ne,t,imageLow,true_and]
        exact ⟨fun e => ⟨⟨v1,v2⟩,e⟩,And.right⟩
      rw [u1];split <;> try simp only [List.length_cons]
      all_goals omega
    refine ⟨A,b,d,?_,?_⟩
    · intro x h1 h2 h3
      rcases List.mem_cons.mp h1 with rfl|s
      · exact Classical.byContradiction fun z => h ⟨h2,h3,z⟩
      exact e _ s h2 h3
    rw [List.filter_cons];split <;> try simp only [List.length_cons]
    all_goals omega

def injections (F : List Gate) (tag : Gate → Mask) :=
  ((F.filter (mix F tag)).map incoming)

theorem supplied (p : Forward F (F.map tag)) (c : Quiet F tag 3) (w : x ∈ wires F)
    (h : mark F tag 3 x) (v : image x ≠ 0) : x &&& stripe 2 ∈ sums (injections F tag) := by
  suffices ∀ G, G ⊆ F → wellFormed G → ∀ z ∈ wires G, mark F tag 3 z →
      image z ≠ 0 → z &&& stripe 2 ∈ sums (injections F tag) from this F (List.Subset.refl _) p.ok.1 x w h v
  intro G
  induction G with
  | nil =>
    intro _ _ z m _ n
    have a : inputs.all (fun y => image y == 0 || y &&& stripe 2 == 0) := by native_decide
    have b := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp a z m)).resolve_left (fun t => n (beq_iff_eq.mp t))
    rw [beq_iff_eq.mp b];exact Innovations.zero _
  | cons g G ih =>
    intro sub ok z m b n
    obtain ⟨a,u⟩ := List.cons_subset.mp sub
    obtain ⟨⟨l,r⟩,q⟩ := wf_cons.mp ok
    rcases List.mem_cons.mp m with rfl|m
    · obtain ⟨e,k⟩ := parents p c (by decide) a b
      have both (y : image g.1 = 0 ∨ image g.2 = 0) : incoming g ∈ sums (injections F tag) := by
        by_cases t : incoming g = 0
        · rw [t];exact Innovations.zero _
        exact memberSum (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨a,by simp only [mix,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne];exact ⟨⟨⟨b,n⟩,y⟩,t⟩⟩,rfl⟩)
      rw [show val g &&& stripe 2 = g.1 &&& stripe 2 ^^^ (g.2 &&& stripe 2) by unfold val;bv_decide]
      apply Innovations.add
      · by_cases t : image g.1 = 0
        · simpa [incoming,t] using both (.inl t)
        exact ih u q _ l e t
      by_cases t : image g.2 = 0
      · have nz : image g.1 ≠ 0 := by intro f;apply n;rw [val,imageXor,t,f];simp
        simpa only [incoming,if_neg (show ¬(image g.1 == 0) = true from fun e => nz (beq_iff_eq.mp e))] using both (.inr t)
      exact ih u q _ r k t
    exact ih u q _ m b n

theorem three (p : Forward F (F.map tag)) (c : Quiet F tag 3) :
    3 ≤ (F.filter (mix F tag)).length := by
  let A := (primary (col 3)).take 3
  have a : A.length = 3 ∧ IndependentAt (stripe 2) A ∧ A.all (fun x => image x != 0) := by
    unfold IndependentAt;native_decide
  have k := rankOf (K:=injections F tag) a.2.1 (by
    intro x m
    obtain ⟨e,b⟩ := marked3 p c (List.mem_of_mem_take m)
    exact supplied p c e b (bne_iff_ne.mp (List.all_eq_true.mp a.2.2 x m)))
  rwa [a.1,injections,List.length_map] at k
end MC.Cut.Strip.Joint
