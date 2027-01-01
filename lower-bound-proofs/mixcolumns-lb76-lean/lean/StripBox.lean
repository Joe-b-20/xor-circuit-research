import StripSplit
import CutStage
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000
variable {F T G : List Gate} {g : Gate} {U I : Word} {tag : Gate → Mask} {j : Nat}

/-- Extend the original stage separately for each of the two projections.
The extra source must cost nothing on the charged part and its parents must
already be available. The program is stored in reverse topological order. -/
def accept (I : Word) (j : Nat) (g : Gate) :=
  dropHigh j && (val g &&& paidMask j == 0) && I.contains g.1 && I.contains g.2
def box (I : Word) (j : Nat) : List Gate → Word
  | [] => I
  | g::F => let J := box I j F
            if accept J j g then val g :: J else J

theorem boxInfo (I : Word) (j : Nat) (F : List Gate) :
    I ⊆ box I j F ∧ (if dropHigh j then Permits I (box I j F) j else box I j F = I) ∧
    ∀ x ∈ box I j F, x ∈ I ∨ ∃ g ∈ F, val g = x ∧ g.1 ∈ box I j F ∧ g.2 ∈ box I j F := by
  induction F with
  | nil =>
    rw [box]
    refine ⟨List.Subset.refl _,?_,fun _ h => .inl h⟩
    split
    · exact fun _ h => .inl h
    · rfl
  | cons g F ih =>
    obtain ⟨a,b,c⟩ := ih
    rw [box]
    split
    next y =>
      obtain ⟨u,l⟩ := Bool.and_eq_true_iff.mp y
      obtain ⟨v,r⟩ := Bool.and_eq_true_iff.mp u
      obtain ⟨d,z⟩ := Bool.and_eq_true_iff.mp v
      rw [if_pos d] at b ⊢
      refine ⟨fun _ h => List.mem_cons_of_mem _ (a h),?_,?_⟩
      · intro x m
        rcases List.mem_cons.mp m with rfl|s
        · exact .inr (beq_iff_eq.mp z)
        exact b _ s
      intro x m
      rcases List.mem_cons.mp m with rfl|s
      · exact .inr ⟨g,List.mem_cons_self,rfl,List.mem_cons_of_mem _ (List.contains_iff_mem.mp r),
          List.mem_cons_of_mem _ (List.contains_iff_mem.mp l)⟩
      rcases c _ s with k|⟨h,t,e,o,p⟩
      · exact .inl k
      exact .inr ⟨h,List.mem_cons_of_mem _ t,e,List.mem_cons_of_mem _ o,List.mem_cons_of_mem _ p⟩
    refine ⟨a,b,?_⟩
    intro x m
    rcases c _ m with k|⟨h,t,e,o,p⟩
    · exact .inl k
    exact .inr ⟨h,List.mem_cons_of_mem _ t,e,o,p⟩

theorem sameGate {k : Gate} (r : Fresh F) (a : g ∈ F) (b : k ∈ F)
    (e : val k = val g) : k = g := by
  induction F with
  | nil => contradiction
  | cons h F ih =>
    rcases List.mem_cons.mp a with rfl|m <;> rcases List.mem_cons.mp b with u|n
    · exact u
    · exact (r.1 (e ▸ tailVal (List.mem_map_of_mem n))).elim
    · subst k;exact (r.1 (e.symm ▸ tailVal (List.mem_map_of_mem m))).elim
    · exact ih r.2 m n

theorem sealBox (r : Fresh F) (s : Sealed I F) (j : Nat) : Sealed (box I j F) F := by
  intro g m h
  obtain ⟨a,_,c⟩ := boxInfo I j F
  rcases c _ h with u|⟨k,t,e,o,p⟩
  · exact ⟨a (s _ m u).1,a (s _ m u).2⟩
  rw [sameGate r m t e] at o p
  exact ⟨o,p⟩

theorem acceptAll (m : g ∈ F) (a : g.1 ∈ box I j F) (b : g.2 ∈ box I j F)
    (d : dropHigh j) (v : val g &&& paidMask j = 0)
    (w : wellFormed F) (r : Fresh F) : val g ∈ box I j F := by
  induction F with
  | nil => contradiction
  | cons h F ih =>
    obtain ⟨⟨l,u⟩,s⟩ := wf_cons.mp w
    have old : ∀ x ∈ wires F, x ∈ box I j (h::F) → x ∈ box I j F := by
      intro x t o
      rw [box] at o;split at o
      · exact (List.mem_cons.mp o).resolve_left (fun e => r.1 (e ▸ t))
      exact o
    rcases List.mem_cons.mp m with eq|q
    · subst h
      have c : accept (box I j F) j g := by
        simp [accept,d,v,old _ l a,old _ u b]
      rw [box,if_pos c];exact List.mem_cons_self
    have z := allWires s q
    have e := ih q (old _ (z (by simp [eqn] : g.1 ∈ eqn g)) a)
      (old _ (z (by simp [eqn] : g.2 ∈ eqn g)) b) s r.2
    rw [box];split
    · exact List.mem_cons_of_mem _ e
    exact e

theorem captured (w : wellFormed F) (r : Fresh F) (d : dropHigh j)
    (wf : containsAll I G) (sub : G ⊆ F) (raw : I ⊆ inputs)
    (h : ∀ x ∈ I, x &&& ~~~(paidMask j) = x) :
    G.map val ++ I ⊆ box (stage F) j F := by
  induction G with
  | nil => exact (raw.trans (stageInfo r).1).trans (boxInfo _ _ _).1
  | cons g G ih =>
    obtain ⟨a,b⟩ := List.cons_subset.mp sub
    have m := localMask wf _ h (val g) List.mem_cons_self
    obtain ⟨l,v,q⟩ := wf
    have t := ih q b
    have z : val g &&& paidMask j = 0 := by bv_decide
    exact List.cons_subset.mpr ⟨acceptAll a (t l) (t v) d z w r,t⟩
end MC.Cut.Strip
