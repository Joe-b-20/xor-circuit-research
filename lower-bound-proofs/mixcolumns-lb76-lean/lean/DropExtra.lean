import DropRules
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- Additional savings from results that are already held before the replay. -/
def Already (F : List Gate) (ρ : Mask → Mask) (A : Nat → Mask → Prop)
    (V : Nat → Mask → Mask) (D E : Gate → Bool) (P : Bundle.Plan) :=
  ∀ g ∈ F, E g → ¬D g ∧ val g ∉ stage F ∧ InHand F ρ A V P (val g)

theorem extendRun {E : Gate → Bool} (q : Rules F ρ A V D) (s : Supply F ρ A V P)
    (b : Build [] P) (extra : Already F ρ A V D E P) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ (∀ x ∈ wires G, InHand F ρ A V Q x) ∧
    Bundle.totalCost Q + (G.filter D).length + (G.filter E).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤ Bundle.totalCost P + G.length := by
  induction G with
  | nil => exact ⟨P,b,stays _,fun _ m => s.base q ((stageInfo q.ok.fr).1 m),by simp⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,sb⟩ := List.cons_subset.mp sub
    obtain ⟨R,c,inc,h,d⟩ := ih o sb
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.length_cons]
    by_cases e : E g
    · obtain ⟨dn,n,f⟩ := extra _ m e
      refine ⟨R,c,inc,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact f.grow inc
        exact h _ z
      rw [if_neg dn,if_pos e,if_neg (fun y => n (List.contains_iff_mem.mp y)),List.length_cons];omega
    rw [if_neg e]
    by_cases n : val g ∈ stage F
    · have y : ¬D g := fun f => (q.free m f).1 n
      refine ⟨R,c,inc,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact (s.grow inc.base).base q n
        exact h _ z
      rw [if_neg y,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c1,z,k,r⟩ := step q (s.grow inc.base) c m n (h _ u) (h _ v)
    refine ⟨Q,c1,grow inc z,?_,?_⟩
    · intro x j;rcases List.mem_cons.mp j with rfl|j
      · exact k
      exact (h _ j).grow z
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at r ⊢ <;> omega

def Covered (F : List Gate) (ρ : Mask → Mask) (s k : Nat) (P : Bundle.Plan) :=
  ∀ g ∈ F, val g ∉ stage F → ∀ i ∈ positions, block i = s → usedAt F i (val g) →
    ¬localTo k (seeAt i (ρ (val g))) → ∀ x, (x = g.1 ∨ x = g.2) → x ∉ stage F →
    localTo k (seeAt i (ρ x)) → seeAt i (ρ x) ∈ top P

def Edge (F : List Gate) (ρ : Mask → Mask) (s k : Nat) (P : Bundle.Plan) :=
  ∀ g ∈ F, val g ∉ stage F → ∀ i, Active F ρ (val g) i →
    ∀ x, x = g.1 ∨ x = g.2 → x ∉ stage F → Across F x → seeAt i (ρ x) ≠ ρ x →
    seeAt i (ρ x) ∈ top P ∨ block i = s ∧ localTo k (seeAt i (ρ x))

theorem Edge.lift (v : Edge F ρ s k P) (inc : top P ⊆ top Q) : Edge F ρ s k Q :=
  fun _ m n _ a _ e h c j => (v _ m n _ a _ e h c j).imp (fun w => inc w) id

theorem cropped (b : Build [] P) (ks : k ∈ positions) (m : x ∈ top P) : erase k x ∈ top P := by
  by_cases d : nib k x = 0
  · have y : x &&& stripe k = 0 := by simpa using MC.Cut.extract _ ks x 0 (d.trans (nib0 _).symm)
    rw [show erase k x = x by unfold erase;bv_decide]
    exact m
  have l := Back.purePlus b.fr _ m k ks d
  rw [show erase k x = 0 by unfold localTo at l;unfold erase;bv_decide];exact List.mem_cons_self

variable {cut : Bool}
theorem Setting.stock (q : Setting F ρ s k) (b : Build [] P) (a : Images F P ρ)
    (l : Edge F ρ s k P) (p : cut = false → Covered F ρ s k P) :
    Supply F ρ (ask F ρ s k) (img ρ s k cut) P := by
  have on (x) (i) (m : seeAt i (ρ x) ∈ top P) : img ρ s k cut i x ∈ top P := by
    unfold img trim;split
    · split
      · exact cropped b q.ks m
      exact m
    exact m
  refine ⟨a,fun x m i u => on x i (topView b u (a x m)),?_⟩
  intro g m n i r x e h ne
  obtain ⟨v,w⟩ := q.ok.closed _ m _ r.1.1 r.1.2.1
  have u : usedAt F i x := by rcases e with rfl|rfl <;> assumption
  have y (d : block i = s) (t : localTo k (seeAt i (ρ x))) : img ρ s k cut i x ∈ top P := by
    cases eq : cut
    · exact p eq _ m n _ r.1.1 d r.1.2.1 (r.2 d) _ e h t
    rw [img,if_pos rfl,trim,if_pos d,show erase k (seeAt i (ρ x)) = 0 by
      unfold localTo at t;unfold erase;bv_decide]
    exact List.mem_cons_self
  by_cases c : Across F x ∧ seeAt i (ρ x) ≠ ρ x
  · rcases l _ m n _ r.1 _ e h c.1 c.2 with z|z
    · exact on _ _ z
    exact y z.1 z.2
  have ac : Active F ρ x i := ⟨r.1.1,u,fun v => Classical.byContradiction fun z => c ⟨v,z⟩⟩
  apply Classical.byContradiction;intro neg;apply ne
  exact ⟨ac,fun d t => neg (y d t)⟩

end
end MC.Cut.Strip.Fold.Triad.Drop
