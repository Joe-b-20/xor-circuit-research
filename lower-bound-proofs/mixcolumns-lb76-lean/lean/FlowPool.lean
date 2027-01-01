import FlowBound
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {f : Ink} {H : List Gate}

def paid (F : List Gate) (f : Ink) (i : Nat) (g : Gate) :=
  g ∈ F ∧ i ∈ usesAt F g ∧ active F f i g

def Duplicate (F : List Gate) (f : Ink) (x : Mask) :=
  ∃ i h j k, paid F f i h ∧ paid F f j k ∧ (i,h) ≠ (j,k) ∧ f i (val h) = x ∧ f j (val k) = x

theorem paidOut (z : paid F f i g) : f i (val g) ∉ stage F := by
  have v := z.2.2
  simp only [active,tax,Bool.and_eq_true] at v
  simpa using v.1.2

theorem initial (p : Valid F) :
    ∃ H, wellFormed H ∧ Fresh H ∧ wires H = stage H ∧ stage H = stage F ∧ kept H ≤ kept F := by
  have aux : ∀ G : List Gate, Fresh G →
      ∃ H, wellFormed H ∧ Fresh H ∧ wires H = stage H ∧ stage H = stage G ∧ H.length ≤ kept G := by
    intro G
    induction G with
    | nil => exact fun _ => ⟨[],rfl,True.intro,rfl,rfl,Nat.le_refl _⟩
    | cons g G ih =>
      intro z
      obtain ⟨H,w,f,l,e,n⟩ := ih z.2
      have old : val g ∉ stage G := fun a => z.1 ((stageInfo z.2).2.1 a)
      by_cases a : keepGate (stage G) g
      · have m : keepGate (stage H) g := by rwa [e]
        have s : stage (g::H) = val g :: stage H := by rw [stage,if_pos m]
        have u : stage (g::G) = val g :: stage G := by rw [stage,if_pos a]
        obtain ⟨⟨_,b⟩,c⟩ := (show (singleLane (val g) ∧ g.1 ∈ stage G) ∧ g.2 ∈ stage G by
          simpa only [keepGate,Bool.and_eq_true,List.contains_iff_mem] using a)
        refine ⟨g::H,wf_cons.mpr ⟨⟨by rwa [l,e],by rwa [l,e]⟩,w⟩,
          ⟨by rwa [l,e],f⟩,?_,by rw [s,u,e],?_⟩
        · rw [s,←l];rfl
        rw [kept,u,List.filter_cons,if_pos (List.contains_iff_mem.mpr List.mem_cons_self),
          List.length_cons,List.length_cons]
        apply Nat.succ_le_succ
        apply Nat.le_trans n
        unfold kept
        apply countMono
        intro k t;exact List.contains_iff_mem.mpr (List.mem_cons_of_mem _ (List.contains_iff_mem.mp t))
      have u : stage (g::G) = stage G := by rw [stage,if_neg a]
      refine ⟨H,w,f,l,e.trans u.symm,?_⟩
      rw [kept,u,List.filter_cons,if_neg (fun r => old (List.contains_iff_mem.mp r))]
      exact n
  obtain ⟨H,w,f,l,e,n⟩ := aux _ p.fr
  exact ⟨H,w,f,l,e,Nat.le_trans (List.length_filter_le _ _) n⟩

structure Pool (F : List Gate) (f : Ink) (H : List Gate) : Prop where
  wf : wellFormed H
  fr : Fresh H
  full : wires H = stage H
  cover : stage F ⊆ stage H
  cost : kept H + Lens.saving F (active F f) ≤ kept F + Lens.saving F (tax F H f)
  bonus : ∀ x ∈ stage H, Duplicate F f x →
    kept H + Lens.saving F (active F f) < kept F + Lens.saving F (tax F H f)

theorem startPool (p : Valid F) (f : Ink) : ∃ H, Pool F f H := by
  obtain ⟨H,w,r,a,b,c⟩ := initial p
  have v : tax F H f = active F f := by funext i g;simp only [active,tax,b]
  refine ⟨H,w,r,a,by rw [b];exact List.Subset.refl _,by rw [v];omega,?_⟩
  rintro x m ⟨_,_,_,_,y,_,_,rfl,_⟩
  exact (paidOut y (b ▸ m)).elim


def added (F H : List Gate) (f : Ink) (x : Mask) (w : Nat × Gate) :=
  tax F H f w.1 w.2 && f w.1 (val w.2) == x

theorem increases (f : Ink) (F H : List Gate)
    (u : stage (g::H) = val g :: stage H) :
    Lens.saving F (tax F H f) +
      ((slots F).filter (added F H f (val g))).length ≤ Lens.saving F (tax F (g::H) f) := by
  apply MC.Cut.disjoint
  · intro w a
    have ne : ¬tax F H f w.1 w.2 := by simpa using a
    suffices ¬tax F (g::H) f w.1 w.2 by simpa using this
    intro b
    apply ne
    simp only [tax,u,Bool.and_eq_true] at b ⊢
    have y : f w.1 (val w.2) ∉ stage H := by intro t;exact (by simpa using b.1.2 : f w.1 (val w.2) ∉ val g :: stage H) (List.mem_cons_of_mem _ t)
    exact ⟨⟨b.1.1,by simpa using y⟩,b.2⟩
  · intro w a
    have e := beq_iff_eq.mp (Bool.and_eq_true_iff.mp a).2
    simp [tax,u,e]
  intro w a b
  have ne : ¬tax F H f w.1 w.2 := by simpa using a
  exact ne (Bool.and_eq_true_iff.mp b).1

end
end MC.Cut.Strip.Flow
