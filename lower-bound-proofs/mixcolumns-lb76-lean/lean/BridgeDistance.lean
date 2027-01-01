import BridgeBudget
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Innovations MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 3800000
variable {gs : List Gate} {h i x y z : Mask} {A B Q : Word} {t : Nat}

/-- Nonzero debt prevents even a two-step connection through a short label. -/
theorem noCommon (a : Near x 4) (c : Near y 4) (m : Near z 4) (n : debt x y ≠ 0)
    (p : x = z ∨ Five.Link true gs x z) (q : y = z ∨ Five.Link true gs y z) : False := by
  have u := linked p
  have v := linked q
  have e : (x ^^^ z) ^^^ (y ^^^ z) = x ^^^ y := by bv_decide
  have k : Near (x ^^^ y) 4 := e ▸ u.add v
  have l := smallLaw a m u (by decide) (by decide) (by decide) (by decide) rfl
  have r := smallLaw c m v (by decide) (by decide) (by decide) (by decide) rfl
  have s := smallLaw u v k (by decide) (by decide) (by decide) (by decide) e
  apply n
  rw [debt,← s,← l,← r];bv_decide

theorem patchClose (gs : List Gate) (h : Mask) : patch gs h ⊆ close gs :=
  fun _ m => (linkMem.mp m).1

theorem cutSize {Q : Word} (a : A.Nodup) (c : B.Nodup) (la : A.length = t) (lb : B.length = t)
    (o : Off gs A B) (n : Q.Nodup) (s : A ⊆ Q) (u : B ⊆ Q)
    (no : ∀ z ∈ Q, ∀ x ∈ A, ∀ y ∈ B, (x = z ∨ Five.Link true gs x z) →
      (y = z ∨ Five.Link true gs y z) → False) :
    2*(t*Q.length) ≤ (holes true gs Q).length + 2*(t*t) := by
  by_cases w : ∃ z ∈ Q, z ∉ A ++ B
  · obtain ⟨z,m,k⟩ := w
    have i : z ∉ A := fun j => k (List.mem_append.mpr (.inl j))
    have j : z ∉ B := fun j => k (List.mem_append.mpr (.inr j))
    have l : 2*t + (holes true gs (Q.erase z)).length ≤ (holes true gs Q).length := by
      by_cases p : ∃ x ∈ A, Five.Link true gs x z
      · obtain ⟨x,f,g⟩ := p
        rw [← lb]
        exact Dense.remove n m c u j (fun y r v => no _ m x f y r (.inr g) (.inr v.sym))
      rw [← la]
      exact Dense.remove n m a s i (fun x f v => p ⟨x,f,v.sym⟩)
    have lq : Q.length = (Q.erase z).length + 1 := by
      rw [List.length_erase_of_mem m];have := List.length_pos_of_mem m;omega
    have v := cutSize a c la lb o (n.erase z)
      (fun x f => (List.mem_erase_of_ne (show x ≠ z from fun e => i (e ▸ f))).mpr (s f))
      (fun y f => (List.mem_erase_of_ne (show y ≠ z from fun e => j (e ▸ f))).mpr (u f))
      (fun _ f => no _ (List.mem_of_mem_erase f))
    rw [lq,Nat.mul_succ];omega
  have r : Q ⊆ A ++ B := fun x f => Classical.byContradiction (fun v => w ⟨x,f,v⟩)
  have bnd := subLen n r
  rw [List.length_append,la,lb] at bnd
  have v := Nat.mul_le_mul_left t bnd
  rw [Nat.mul_add] at v
  have d := Dense.block (gs:=gs) (t:=true) n c u a s (fun _ f g => o _ f _ g (.inl rfl))
  have bnd' := (Dense.minimumSum (U:=A) (k:=t) (f:=fun x => (misses true gs B x).length) (by
    intro x f
    have e : misses true gs B x = B := by
      apply List.filter_eq_self.mpr;intro y g
      have l : ¬ Five.Link true gs x y := fun v => o _ f _ g (.inr v)
      simp [l]
    dsimp only;rw [e,lb];exact Nat.le_refl _)).1
  rw [la] at bnd'
  omega
termination_by Q.length
decreasing_by rw [List.length_erase_of_mem m];have := List.length_pos_of_mem m;omega

theorem neighborhood (fr : Fresh gs) (p : Source gs h i)
    (a : t ≤ (patch gs h).length) (c : t ≤ (patch gs i).length) :
    2*(t*(close gs).length) ≤ (holes true gs (close gs)).length + 2*(t*t) := by
  have f := List.take_sublist (l:=patch gs h) t
  have g := List.take_sublist (l:=patch gs i) t
  have d := p.info
  refine cutSize (A:=(patch gs h).take t) (B:=(patch gs i).take t)
    ((patchND fr h).sublist f) ((patchND fr i).sublist g)
    (by simp [Nat.min_eq_left a]) (by simp [Nat.min_eq_left c])
    (fun x l y r => d.2.2.2.2.2 _ (f.subset l) _ (g.subset r))
    ((aND fr).filter _) (fun _ l => patchClose _ _ (f.subset l))
    (fun _ r => patchClose _ _ (g.subset r)) ?_
  intro z m x l y r
  have u := f.subset l
  have v := g.subset r
  exact noCommon (patchInfo u).1 (patchInfo v).1 (of_decide_eq_true (List.mem_filter.mp m).2)
    (by rw [patchDebt d.2.2.1 u v];exact d.2.2.2.1)

theorem clash (ok : Run true gs) (w : b gs ≤ 2) : ∃ h i, Source gs h i := by
  apply Classical.byContradiction;intro no
  have l := funding (L:=[]) ok (by
    intro e m h p i q
    have z : debt h i = 0 := Classical.byContradiction (fun r => no ⟨h,i,e,m,p,q,r⟩)
    rw [(requestPair p q).2,z];exact zero _)
  rw [List.length_nil] at l;omega

theorem neighborhoodBill (ok : Run true gs) (fr : Fresh gs) (a : Ample gs) (w : b gs ≤ 2) :
    2*((3-(far gs).length)* (close gs).length) ≤
      (holes true gs (close gs)).length + 2*((3-(far gs).length)*(3-(far gs).length)) := by
  obtain ⟨h,i,s⟩ := clash ok w
  have := positive fr a s.info.1
  have := positive fr a s.info.2.1
  exact neighborhood fr s (by omega) (by omega)
end
#print axioms MC.Bridge.neighborhoodBill
end MC.Bridge
