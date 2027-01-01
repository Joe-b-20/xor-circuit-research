import RelayLive
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
theorem joined (a : Arm F ρ P z x) (b : Arm F ρ P z y)
    (e : ρ z = ρ x ^^^ ρ y)
    (u : Active F ρ z i) (v : Active F ρ z j) (d : block i ≠ block j) :
    ∃ l ∈ top P, ∃ h ∈ top P, ρ z = l ^^^ h := by
  have c : Across F z := ⟨i,u.1,j,v.1,u.2.1,v.2.1,d⟩
  have eq (i) (u : Active F ρ z i) : ρ z = seeAt i (ρ x) ^^^ seeAt i (ρ y) := by
    have m := u.2.2 c
    unfold seeAt at m ⊢;bv_decide
  have same (i) (u : Active F ρ z i) : seeAt i (ρ x) = ρ x ↔ seeAt i (ρ y) = ρ y := by
    have m := eq _ u;bv_decide
  have alt (i) (u : Active F ρ z i) (m : seeAt i (ρ x) ≠ ρ x) :
      ∃ l ∈ top P, ∃ h ∈ top P, ρ z = l ^^^ h :=
    ⟨_,a.hidden _ u c m,_,b.hidden _ u c (mt (same _ u).mpr m),eq _ u⟩
  by_cases m : seeAt i (ρ x) = ρ x
  · by_cases n : seeAt j (ρ x) = ρ x
    · exact ⟨_,a.shared _ _ u v d m n,_,b.shared _ _ u v d ((same _ u).mp m) ((same _ v).mp n),e⟩
    exact alt _ v n
  exact alt _ u m

theorem relayStep (p : Valid F) (a : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (al : Aligned F ρ) (b : Build H P) (img : Images F P ρ) (cut : Border F ρ P)
    (m : g ∈ F) (n : val g ∉ stage F) (l : Held F ρ P g.1) (h : Held F ρ P g.2) :
    ∃ Q, Build H Q ∧ Extends P Q ∧ Held F ρ Q (val g) ∧
      Bundle.totalCost Q + (if freeMap F ρ g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have L := armOf p b img cut m n (.inl rfl) l
  have R := armOf p b img cut m n (.inr rfl) h
  have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := a _ _
  have lin (i) : seeAt i (ρ (val g)) = seeAt i (ρ g.1) ^^^ seeAt i (ρ g.2) := by
    unfold seeAt;bv_decide
  by_cases c : ∃ i j, Active F ρ (val g) i ∧ Active F ρ (val g) j ∧ block i ≠ block j
  · obtain ⟨i,j,u,v,d⟩ := c
    have across : Across F (val g) := ⟨i,u.1,j,v.1,u.2.1,v.2.1,d⟩
    have f := u.2.2 across;have t := v.2.2 across
    by_cases k : freeMap F ρ g
    · refine ⟨P,b,stays _,heldTop b ?_,by simp [k]⟩
      rcases (of_decide_eq_true k).2 with y|y|y
      · have e : ρ (val g) = ρ g.2 := by simp [eq,y]
        rw [e] at f t ⊢;exact R.shared _ _ u v d f t
      · have e : ρ (val g) = ρ g.1 := by simp [eq,y]
        rw [e] at f t ⊢;exact L.shared _ _ u v d f t
      rw [y];exact List.mem_cons_self
    have pure := Flow.overlap u.1 v.1 d t
    rw [f] at pure
    obtain ⟨x,o,y,r,e⟩ := joined L R eq u v d
    rw [e] at pure
    obtain ⟨Q,w,z,t1,s⟩ := b.extendBase o r pure
    exact ⟨Q,w,z,heldTop w (e.symm ▸ t1),by simpa [k] using s⟩
  have same : ∀ i j, Active F ρ (val g) i → Active F ρ (val g) j → block i = block j :=
    fun _ _ u v => Classical.byContradiction fun d => c ⟨_,_,u,v,d⟩
  have localOnly (Q : Bundle.Plan)
      (w : ∀ i, Active F ρ (val g) i → seeAt i (ρ (val g)) ∈ Bundle.stock Q i) :
      Held F ρ Q (val g) := ⟨w,fun _ _ u v d => (d (same _ _ u v)).elim⟩
  by_cases k : freeMap F ρ g
  · refine ⟨P,b,stays _,localOnly _ ?_,by simp [k]⟩
    intro i u
    rcases (of_decide_eq_true k).2 with y|y|y
    · simpa [eq,y] using R.localAt _ u
    · simpa [eq,y] using L.localAt _ u
    rw [y];exact here _ _ (topView b u.1 List.mem_cons_self)
  rw [if_neg k]
  by_cases some : ∃ i, Active F ρ (val g) i
  · obtain ⟨i,u,r⟩ := firstActive some same
    obtain ⟨Q,w,z,t1,s⟩ := b.extendAt u.1 (L.localAt _ u) (R.localAt _ u)
    rw [←lin] at t1
    refine ⟨Q,w,z,localOnly _ ?_,s⟩
    intro j v
    rw [←al _ (tailVal (List.mem_map_of_mem m)) n _ u.1 _ v.1 u.2.1 v.2.1 (same _ _ u v)]
    rcases r _ v with rfl|⟨o,rfl⟩
    · exact t1
    have q : j = 1 ∨ j = 4 := by simpa [dropHigh] using o
    have e : Lens.window (j-1) &&& stripe j = 0 := by rcases q with rfl|rfl <;> decide
    exact List.mem_append_right _ (borrowStock Q o t1 (by unfold seeAt;bv_decide))
  exact ⟨P,b,stays _,localOnly _ (fun _ u => (some ⟨_,u⟩).elim),by omega⟩

end
end MC.Cut.Strip.Fold
