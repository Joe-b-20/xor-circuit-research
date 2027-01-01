import CutErase
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
variable {F T : List Gate} {U I : Word} {tag : Gate → Mask} {j : Nat}

def Sealed (I : Word) (F : List Gate) := ∀ g ∈ F, val g ∈ I → g.1 ∈ I ∧ g.2 ∈ I
def pay (I : Word) (tag : Gate → Mask) (j : Nat) (g : Gate) :=
  !I.contains (val g) && onSite j (tag g)
def portion (I : Word) (tag : Gate → Mask) (F : List Gate) (j : Nat) :=
  (F.filter (pay I tag j)).length

/-- Re-evaluate the selected gates. Every unused wire outside I is set to zero.
Any selected gate with a zero operand can now be implemented by a wire. -/
theorem rerun (wf : wellFormed F) (fr : Fresh F) (inc : inputs ⊆ I) (k : Sealed I F)
    (tag : Gate → Mask) (j : Nat) :
    ∃ (a : Mask → Mask) (Q : List Gate), containsAll (0::I) Q ∧
      (∀ x ∈ wires F, a x ∈ Q.map val ++ (0::I)) ∧
      (∀ x ∈ wires F, x ∈ I → a x = x) ∧ gatesOK j tag F a ∧
      (∀ g ∈ F, val g ∉ I → ¬onSite j (tag g) → a (val g) = 0) ∧
      Q.length = (F.filter (fun g => pay I tag j g && a g.1 != 0 && a g.2 != 0)).length := by
  induction F with
  | nil =>
    exact ⟨id,[],True.intro,fun _ m => List.mem_cons_of_mem _ (inc m),fun _ _ _ => rfl,
      fun _ m => by contradiction,fun _ m => by contradiction,rfl⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,w⟩ := wf_cons.mp wf
    obtain ⟨a,Q,r,s,t,d,z,l⟩ := ih w fr.2 (fun _ m => k _ (List.mem_cons_of_mem _ m))
    let y := if val g ∈ I then val g else if onSite j (tag g) then a g.1 ^^^ a g.2 else 0
    let b : Mask → Mask := fun x => if x = val g then y else a x
    have old (x) (m : x ∈ wires G) : b x = a x :=
      if_neg fun (e : x = val g) => fr.1 (e ▸ m)
    have top : b (val g) = y := if_pos rfl
    have act : gatesOK j tag (g::G) b := by
      intro h m e
      rcases List.mem_cons.mp m with rfl|i
      · rw [top,old _ u,old _ v]
        unfold y;split
        next q =>
          obtain ⟨c,f⟩ := k _ List.mem_cons_self q
          rw [t _ u c,t _ v f];rfl
        rfl
      have a1 := allWires w i
      rw [old _ (a1 (by simp [eqn] : val h ∈ eqn h)),old _ (a1 (by simp [eqn] : h.1 ∈ eqn h)),
        old _ (a1 (by simp [eqn] : h.2 ∈ eqn h))]
      exact d _ i e
    have fix : ∀ x ∈ wires (g::G), x ∈ I → b x = x := by
      intro x m q
      rcases List.mem_cons.mp m with rfl|i
      · rw [top];exact if_pos q
      exact (old x i).trans (t _ i q)
    have nil : ∀ h ∈ g::G, val h ∉ I → ¬onSite j (tag h) → b (val h) = 0 := by
      intro h m q o
      rcases List.mem_cons.mp m with rfl|i
      · rw [top];simp [y,q,o]
      rw [old _ (tailVal (List.mem_map_of_mem i))];exact z _ i q o
    let use := fun h : Gate => pay I tag j h && b h.1 != 0 && b h.2 != 0
    have len : Q.length = (G.filter use).length := by
      rw [l]
      congr 1
      apply List.filter_congr
      intro h m
      have e := allWires w m
      unfold use
      rw [old _ (e (by simp [eqn] : h.1 ∈ eqn h)),old _ (e (by simp [eqn] : h.2 ∈ eqn h))]
    have prev : ∀ x ∈ wires G, b x ∈ Q.map val ++ (0::I) := by
      intro x m;rw [old _ m];exact s _ m
    by_cases hit : use g = true
    · have a1 := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp hit).1).1
      have a2 := (Bool.and_eq_true_iff.mp a1).2
      refine ⟨b,(b g.1,b g.2)::Q,⟨prev _ u,prev _ v,r⟩,?_,fix,act,nil,?_⟩
      · intro x m
        rcases List.mem_cons.mp m with rfl|i
        · rw [act g List.mem_cons_self a2];exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (prev _ i)
      change _ = ((g::G).filter use).length
      rw [List.filter_cons,if_pos hit,List.length_cons,List.length_cons,len]
    refine ⟨b,Q,r,?_,fix,act,nil,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|i
      · have zero : (0 : Mask) ∈ Q.map val ++ (0::I) :=
          List.mem_append.mpr (.inr List.mem_cons_self)
        by_cases h : val g ∈ I
        · rw [fix _ List.mem_cons_self h]
          exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h))
        by_cases o : onSite j (tag g)
        · rw [act g List.mem_cons_self o]
          by_cases c : b g.1 = 0
          · rw [c,show ∀ z : Mask, 0 ^^^ z = z by intro z;bv_decide];exact prev _ v
          have e : b g.2 = 0 := by
            apply Classical.byContradiction;intro n
            exact hit (Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
              ⟨Bool.and_eq_true_iff.mpr ⟨by simp [h],o⟩,bne_iff_ne.mpr c⟩,bne_iff_ne.mpr n⟩)
          rw [e,show ∀ z : Mask, z ^^^ 0 = z by intro z;bv_decide];exact prev _ u
        rw [nil _ List.mem_cons_self h o];exact zero
      exact prev _ i
    change _ = ((g::G).filter use).length
    rw [List.filter_cons,if_neg hit,len]
end MC.Cut
