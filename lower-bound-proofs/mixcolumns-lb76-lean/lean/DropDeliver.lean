import DropExtra
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

def Trimmed (P : Bundle.Plan) (ρ : Mask → Mask) (s k : Nat) :=
  ∀ i ∈ positions, ∀ x ∈ primary (col i), trim s k i (ρ x) ∈ Bundle.stock P i
def Exceptions (P : Bundle.Plan) (ρ : Mask → Mask) (s k : Nat) :=
  ∀ i ∈ positions, block i = s → ∀ x ∈ primary (col i), localTo k (ρ x) → ρ x ∈ top P

theorem Setting.getPaid (q : Setting F ρ s k) (b : Build [] P) (a : Images F P ρ)
    (e : Edge F ρ s k P) (p : Covered F ρ s k P) (o : Exceptions P ρ s k) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Paid Q ρ ∧
      Bundle.totalCost Q + (F.filter (freeMap F ρ)).length + kept F ≤ Bundle.totalCost P + F.length := by
  obtain ⟨Q,c,inc,h,cost⟩ := run (q.rules false) (q.stock b a e (fun _ => p))
    b q.ok.ok.1 (List.Subset.refl _)
  have be : saved F ρ s k false = freeMap F ρ := by funext g;simp [saved]
  rw [be] at cost
  refine ⟨Q,c,inc,?_,cost⟩
  intro i d x m
  by_cases u : block i = s ∧ localTo k (ρ x)
  · exact here _ _ (inc (o i d u.1 x m u.2))
  have t := (q.lin.comm _ d x).trans (congrArg ρ (Lens.dest d m))
  have ask1 : ask F ρ s k i x := ⟨⟨d,selected m,fun _ => t⟩,
    fun v l => u ⟨v,by rwa [t] at l⟩⟩
  rw [←t]
  exact (h _ (q.ok.ok.2 _ (RankEdit.over i d m))).get _ ask1

theorem Setting.getTrim (q : Setting F ρ s k) (b : Build [] P) (a : Images F P ρ)
    (e : Edge F ρ s k P) {E : Gate → Bool}
    (extra : Already F ρ (ask F ρ s k) (img ρ s k true) (saved F ρ s k true) E P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Trimmed Q ρ s k ∧
      Bundle.totalCost Q + (F.filter (saved F ρ s k true)).length + (F.filter E).length +
      kept F ≤ Bundle.totalCost P + F.length := by
  obtain ⟨Q,c,inc,h,cost⟩ := extendRun (q.rules true) (q.stock b a e (by simp))
    b extra q.ok.ok.1 (List.Subset.refl _)
  refine ⟨Q,c,inc.base,?_,cost⟩
  intro i d x m
  by_cases u : block i = s ∧ localTo k (ρ x)
  · obtain ⟨eq,n⟩ := u
    have z : trim s k i (ρ x) = 0 := by
      unfold trim;rw [if_pos eq];unfold localTo at n;unfold erase;bv_decide
    rw [z];exact here _ _ List.mem_cons_self
  have t := (q.lin.comm _ d x).trans (congrArg ρ (Lens.dest d m))
  have ask1 : ask F ρ s k i x := ⟨⟨d,selected m,fun _ => t⟩,
    fun v l => u ⟨v,by rwa [t] at l⟩⟩
  have z := (h _ (q.ok.ok.2 _ (RankEdit.over i d m))).get _ ask1
  simpa only [img,t,↓reduceIte] using z

theorem disjoint (q : Setting F ρ s k) (m : Mixed F ρ s k g) : ¬freeMap F ρ g := by
  obtain ⟨_,i,_,_,_,t,x,h,_,y,d⟩ := m
  intro w;have r := (of_decide_eq_true w).2
  have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := q.lin.linear _ _
  unfold localTo at y t;unfold seeAt at t y d
  rcases h with rfl|rfl <;> bv_decide

theorem savings (q : Setting F ρ s k) :
    (F.filter (saved F ρ s k true)).length =
      (F.filter (freeMap F ρ)).length + (mix F ρ s k).length := by
  unfold mix
  suffices ∀ L : List Gate, (L.filter (saved F ρ s k true)).length =
      (L.filter (freeMap F ρ)).length + (L.filter (fun g => decide (Mixed F ρ s k g))).length
    from this _
  intro L;induction L with
  | nil => rfl
  | cons g L ih =>
    by_cases d : Mixed F ρ s k g
    · have z := disjoint q d
      simp only [List.filter_cons,show saved F ρ s k true g = true by simp [saved,d],
        decide_eq_true d,if_neg z,↓reduceIte,List.length_cons]
      omega
    cases v : freeMap F ρ g <;>
      simp only [List.filter_cons,show saved F ρ s k true g = freeMap F ρ g by simp [saved,d],
        v,decide_eq_false d,Bool.false_eq_true,↓reduceIte,List.length_cons] <;> omega

theorem Setting.trimCost (q : Setting F ρ s k) (b : Build [] P) (a : Images F P ρ)
    (e : Edge F ρ s k P) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Trimmed Q ρ s k ∧
      Bundle.totalCost Q + (F.filter (freeMap F ρ)).length + (mix F ρ s k).length +
      kept F ≤ Bundle.totalCost P + F.length := by
  obtain ⟨Q,c,l,o,h⟩ := q.getTrim b a e (E:=fun _ => false) (by intro g m z;contradiction)
  rw [savings q] at h
  exact ⟨Q,c,l,o,by omega⟩

end
end MC.Cut.Strip.Fold.Triad.Drop
