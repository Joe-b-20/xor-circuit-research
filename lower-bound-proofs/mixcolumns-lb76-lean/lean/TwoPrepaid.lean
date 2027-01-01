import PlanAt88
import QuietPair96
import PairNames

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 4000000
set_option maxRecDepth 15000
variable {F : List Gate} {i : Nat}

/-- In a stripe with positive stage cost, follow paid operands back to
the first stage XOR in that stripe. Both its parents must be inputs. -/
private theorem firstPaid (p : Valid F) (hi : i ∈ positions) (paid : 1 ≤ Joint.paid F i) :
    ∃ g ∈ F, val g ∈ stage F ∧ val g &&& stripe i ≠ 0 ∧
      val g &&& stripe i = val g ∧ g.1 ∈ inputs ∧ g.2 ∈ inputs := by
  obtain ⟨g,mg⟩ := List.exists_mem_of_length_pos
    (show 0 < (F.filter (Joint.used (stage F) i)).length from paid)
  obtain ⟨k,t⟩ := List.mem_filter.mp mg
  obtain ⟨s,n⟩ := Bool.and_eq_true_iff.mp t
  let Q := ∃ g ∈ F, val g ∈ stage F ∧ val g &&& stripe i ≠ 0 ∧
      val g &&& stripe i = val g ∧ g.1 ∈ inputs ∧ g.2 ∈ inputs
  have pure (x : Mask) (m : x ∈ stage F) (a : x &&& stripe i ≠ 0) :
      x &&& stripe i = x := by
    have nz : nib i x ≠ 0 := fun d => a (by
      rw [extract _ hi x 0 (d.trans (nib0 _).symm)];simp)
    exact (stageInfo p.fr).2.2.1 x m i hi nz
  have w : val g ∈ wires F := List.mem_append_left _ (List.mem_map_of_mem k)
  suffices val g ∈ stage F → val g &&& stripe i ≠ 0 → val g ∉ inputs → Q from
    this (List.contains_iff_mem.mp s) (bne_iff_ne.mp n) (fresh_outside p.fr _ (List.mem_map_of_mem k))
  apply ancestors (P := fun x => x ∈ stage F → x &&& stripe i ≠ 0 → x ∉ inputs → Q) p.ok.1 _ _ w
  · intro x m _ _ _ o;exact (o m).elim
  intro a m left right st b out
  have e := pure _ st b
  obtain ⟨u,v⟩ := (stageInfo p.fr).2.2.2.1 _ m st
  have l : a.1 &&& stripe i ≠ 0 := by
    intro zero
    have d : a.2 &&& stripe i ≠ 0 := by unfold val at b;bv_decide
    have q := pure _ v d
    have eq : val a = a.2 := by unfold val at e ⊢;bv_decide
    exact (Nat.lt_irrefl _ (eq ▸ (Core.Trim.stampEarly p.ok.1 p.fr m).2))
  have r : a.2 &&& stripe i ≠ 0 := by
    intro zero
    have q := pure _ u l
    have eq : val a = a.1 := by unfold val at e ⊢;bv_decide
    exact (Nat.lt_irrefl _ (eq ▸ (Core.Trim.stampEarly p.ok.1 p.fr m).1))
  by_cases x : a.1 ∈ inputs
  · by_cases y : a.2 ∈ inputs
    · exact ⟨a,m,st,b,e,x,y⟩
    exact right v r y
  exact left u l x

private theorem onePrepaid (p : Valid F) (A : List MC.Gift.Val)
    (d : (i = 1 ∧ A = MC.Gift.pairs1) ∨ (i = 2 ∧ A = MC.Gift.pairs2))
    (paid : 1 ≤ Joint.paid F i) :
    ∃ g ∈ F, ∃ a ∈ A, val g ∈ stage F ∧ seeAt 2 (val g) = val g ∧
      TwoHoles.image (val g) = a := by
  have hi : i ∈ positions := by rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
  obtain ⟨g,m,s,n,e,u,v⟩ := firstPaid p hi paid
  have check : inputs.all (fun x => inputs.all (fun y => decide
      ((x ^^^ y) &&& stripe i ≠ 0 → (x ^^^ y) &&& stripe i = (x ^^^ y) →
       seeAt 2 (x ^^^ y) = (x ^^^ y) ∧ TwoHoles.image (x ^^^ y) ∈ A))) := by
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  obtain ⟨q,b⟩ := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check _ u) _ v) n e
  exact ⟨g,m,_,b,s,q,rfl⟩

theorem stages2 (p : Valid F) (s : Plan88 F) :
    (∃ g ∈ F, ∃ a ∈ MC.Gift.pairs1, val g ∈ stage F ∧ seeAt 2 (val g) = val g ∧
      TwoHoles.image (val g) = a) ∧
    (∃ g ∈ F, ∃ b ∈ MC.Gift.pairs2, val g ∈ stage F ∧ seeAt 2 (val g) = val g ∧
      TwoHoles.image (val g) = b) := by
  obtain ⟨P,rfl,t,e⟩ := s
  obtain ⟨a,b,_⟩ := Bundle.Stage.paidFacts t (Nat.le_of_eq e)
  exact ⟨onePrepaid p _ (.inl ⟨rfl,rfl⟩) a,onePrepaid p _ (.inr ⟨rfl,rfl⟩) b⟩
end MC.Cut.Strip.Fold.Triad.QuietRoutes
