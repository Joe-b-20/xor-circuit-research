import LocalBank
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}

/-- If shared local outputs have local operands, it is enough to pay for
    each port image from the stage and local shared ancestors of that block.
    A relabeling that can do this would strictly reduce the sum of cone sizes. -/
theorem noLocalShift (p : Least F) (w : Window B M) (c : LocalClosed F B M)
    (s : 0 < (carriers F B M).length) (f : Mask → Mask)
    (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (fix : ∀ x, x &&& M = x → f x = x)
    (on : ∀ r ∈ blocks, B r → ∀ x, port F B x → reaches F (singleBlock r) x →
      x &&& M ≠ x → f x ∈ pool F B M r) : False := by
  have cut (r) (u : r ∈ blocks) (b : B r) (x) (m : port F B x)
      (d : reaches F (singleBlock r) x) : f x ∈ pool F B M r := by
    by_cases k : x &&& M = x
    · rw [fix _ k];exact available p.valid m.1 d k
    exact on r u b x m d k
  have step {B : Nat → Bool} (g : Gate) (m : g ∈ F) (d : reaches F B (val g)) (x) (h : x = g.1 ∨ x = g.2) :
      reaches F B x := by
    have t := follow m d
    rcases h with rfl|rfl
    · exact t.1
    exact t.2
  have w1 : Offers F B (updated F B M f) := by
    intro i h t
    obtain ⟨y,z⟩ := sliced p.valid h B
    obtain ⟨q,a⟩ := mapSources y lin (T:=pool F B M i) (by
      intro g o x v d
      have u := (List.mem_filter.mp (List.mem_filter.mp o).1)
      exact cut i h t x ⟨v,g,slicedSub _ _ _ o,d⟩
        (step g u.1 (of_decide_eq_true u.2).2 x d))
    refine ⟨ready (localPartRun p.valid t c) q,?_⟩
    intro j u e x k
    have dest : target B x := ⟨j,u,by rw [e];exact t,k⟩
    rw [updated,List.map_append,List.append_assoc]
    rcases List.mem_append.mp (z j u e k) with l|l
    · exact List.mem_append.mpr (.inl (by rw [←fix x (w.outputs x dest)];exact a _ l))
    exact List.mem_append.mpr (.inr (available p.valid l ⟨j,u,beq_iff_eq.mpr e,x,k,.here⟩ (w.outputs x dest)))
  let R := (remnant F B).map (relabel f)
  have run : containsAll (free F B) R := by
    have q : Minimum F := ⟨p.valid.ok,p.shortest⟩
    apply (mapSources (residualExact q B).1.1 lin (T:=free F B) _).1
    intro g m x v d
    obtain ⟨i,h,t,j⟩ := step g (List.mem_filter.mp m).1 (remnantReaches p m) x d
    exact poolFree p.valid (cut (block i) (blockMem h) t x ⟨v,g,m,d⟩ ⟨i,h,by simp [singleBlock],j⟩)
  have sub (i) (_ : i ∈ blocks) (_ : B i) : updated F B M f i ⊆ R ++ outside F B := by
    intro g o
    exact List.mem_append.mpr ((List.mem_append.mp o).imp
      (fun h => List.map_subset _ (slicedSub _ _ _) h) (fun h => localPartSub _ _ _ _ h))
  have u : R.length ≤ alone F B := by
    unfold R alone
    rw [List.length_map];have := splitLength F B;omega
  exact Nat.not_lt_of_ge (familyExchange p w1 run sub u) (updatedBill f s)

/-- A singleton block can use any local shared gate, regardless of where
    the original reader occurred in that block. -/
theorem noLocalShiftSingle (p : Least F) (w : Window (singleBlock r) M)
    (c : LocalClosed F (singleBlock r) M) (s : 0 < (carriers F (singleBlock r) M).length)
    (f : Mask → Mask) (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (fix : ∀ x, x &&& M = x → f x = x)
    (on : ∀ x, port F (singleBlock r) x → x &&& M ≠ x →
      f x ∈ 0 :: stage F ∨
      f x ∈ free F (singleBlock r) ∧ reaches F (singleBlock r) (f x) ∧ f x &&& M = f x) :
    False := by
  apply noLocalShift p w c s f lin fix
  intro j _ b x u _ d
  obtain rfl : j = r := beq_iff_eq.mp b
  rcases on x u d with m|⟨a,b,e⟩
  · exact List.mem_append.mpr (.inr m)
  exact available p.valid a b e
#print axioms noLocalShift
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
