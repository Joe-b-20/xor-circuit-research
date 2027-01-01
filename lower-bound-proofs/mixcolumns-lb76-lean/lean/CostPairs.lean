import Shrink
namespace MC.PairRank
open MC.Short MC.Sharing MC.Mark MC.Innovations
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000
attribute [local irreducible] MC.Innovations.lab MC.Mark.unary MC.Short.oddMask MC.Mark.tagged MC.Mark.make index MC.Sharing.pairs

def Cost (n : Nat) (P : Test → Prop) := ∃ U : Word, U.length ≤ n ∧
    ∀ f : Test, Additive f → Short.Zero f U → P f

variable {P Q : Test → Prop} {n m : Nat}
theorem Cost.map (u : Cost n P) (g : ∀ f, Additive f → P f → Q f) : Cost n Q := by
  obtain ⟨U,l,w⟩ := u
  exact ⟨U,l,fun f a z => g f a (w f a z)⟩
theorem Cost.and (p : Cost n P) (q : Cost m Q) : Cost (n+m) (fun f => P f ∧ Q f) := by
  obtain ⟨U,l,w⟩ := p
  obtain ⟨V,k,u⟩ := q
  refine ⟨U ++ V,by rw [List.length_append];omega,?_⟩
  intro f a z
  exact ⟨w _ a (fun _ h => z _ (List.mem_append.mpr (.inl h))),
    u _ a (fun _ h => z _ (List.mem_append.mpr (.inr h)))⟩

theorem Cost.weaken (u : Cost n P) (l : n ≤ m) : Cost m P := by
  obtain ⟨U,k,w⟩ := u
  exact ⟨U,Nat.le_trans k l,w⟩

theorem bit (x : Mask) : Cost 1 (fun f => f x = false) :=
  ⟨[x],Nat.le_refl _,fun _ _ z => z x List.mem_cons_self⟩
theorem edge_flip {x y : Mask} : edge x y ↔ edge y x := by
  unfold edge;rw [BitVec.xor_comm]
theorem across_flip {x y : Mask} {f : Test} (e : across f x y) : across f y x := by
  intro m
  have d := e (edge_flip.mpr m)
  unfold testEdge at *
  rwa [BitVec.xor_comm (slot y),BitVec.xor_comm y x]
def Bundle (x y : Mask) (f : Test) := One f x ∧ One f y ∧ across f x y
def price (x y : Mask) [Decidable (edge x y)] := if edge x y then 4 else 5
instance (x y : Mask) : Decidable (edge x y) := by unfold edge; infer_instance

theorem sorted (x y : Mask) (l : (unary false y).length ≤ (unary false x).length) :
    Cost (price x y) (Bundle x y) := by
  let I := (index (tagged false))[x ^^^ y]?
  let R := raw (unary false x) (unary false y) I
  have le : (shrink R).length ≤ if I.isSome then 4 else 5 := by
    have hx : (unary false x).length ≤ 4 := cap false x
    have hy : (unary false y).length ≤ 4 := cap false y
    by_cases small : (differences (unary false x)).length + (differences (unary false y)).length ≤ 3
    · refine Nat.le_trans (monoLen R) ?_
      unfold R raw;rw [List.length_append,List.length_append]
      cases I <;> simp [extras] <;> omega
    rw [diffLen,diffLen] at small
    exact of_decide_eq_true (heavy (x:=x) (y:=y) (by omega) (by omega) (by omega))
  refine ⟨shrink R,?_,?_⟩
  · apply Nat.le_trans le
    unfold price
    by_cases e : edge x y
    · rw [if_pos e,show I = some (Label (x ^^^ y)) from fixed e];exact Nat.le_refl _
    rw [if_neg e];split <;> decide
  intro f ad z
  have u := shrinkOK ad z
  unfold R raw at u
  refine ⟨oneOf ad (fun _ h => u _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inl h))))),
    oneOf ad (fun _ h => u _ (List.mem_append.mpr (.inl (List.mem_append.mpr (.inr h))))),?_⟩
  intro e
  apply u
  apply List.mem_append.mpr;right
  rw [show I = some (Label (x ^^^ y)) from fixed e]
  exact List.mem_cons_self

theorem bundle (x y : Mask) : Cost (price x y) (Bundle x y) := by
  rcases Nat.le_total (unary false y).length (unary false x).length with h|h
  · exact sorted _ _ h
  have eq : price x y = price y x := by
    unfold price; by_cases m : edge x y
    · rw [if_pos m,if_pos (edge_flip.mp m)]
    rw [if_neg m,if_neg (mt edge_flip.mpr m)]
  rw [eq]
  exact (sorted _ _ h).map (fun _ _ p => ⟨p.2.1,p.1,across_flip p.2.2⟩)

theorem cheap {x y : Mask} (e : edge x y) : Cost 4 (Bundle x y) := by
  simpa only [price,if_pos e] using bundle x y

theorem usual (x y : Mask) : Cost 5 (Bundle x y) := by
  apply (bundle _ _).weaken
  unfold price;split <;> decide
end MC.PairRank
