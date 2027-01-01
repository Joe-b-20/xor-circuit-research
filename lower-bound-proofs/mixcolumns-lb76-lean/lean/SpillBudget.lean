import SpillEdges
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {I : Word} {a b c : Gate}

def allMixed (M : Mask) (g : Gate) :=
  decide (g.1 &&& M ≠ g.1 ∧ g.2 &&& M ≠ g.2 ∧ val g &&& M ≠ val g)

theorem members (m : g ∈ altered F B M) :
    g ∈ F ∧ across F whole B g ∧ mustPay M g ∧ val g &&& M ≠ 0 := by
  obtain ⟨u,v⟩ := List.mem_filter.mp m
  obtain ⟨d,t⟩ := Bool.and_eq_true_iff.mp v
  obtain ⟨a,c⟩ := List.mem_filter.mp u
  exact ⟨a,c,d,fun z => (of_decide_eq_true t).2.2 (List.mem_cons.mpr (.inl z))⟩

theorem threeEdges (u : a ∈ G) (v : b ∈ G) (m : g ∈ G)
    (ne : a ≠ b) (da : a ≠ g) (db : b ≠ g)
    (x : val a ∈ eqn g) (y : val b ∈ eqn g) :
    3 ≤ ((edges G).filter (uses g)).length := by
  have z : val g ∈ eqn g := by simp [eqn]
  obtain ⟨e,d,p⟩ := incident u v ne x y
  obtain ⟨f,h,q⟩ := incident u m da x z
  obtain ⟨j,k,r⟩ := incident v m db y z
  have ef : e ≠ f := by rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> simp [db,da,Ne.symm ne]
  have ej : e ≠ j := by rcases p with rfl|rfl <;> rcases r with rfl|rfl <;> simp [db,da,ne]
  have fj : f ≠ j := by rcases q with rfl|rfl <;> rcases r with rfl|rfl <;> simp [da,ne,Ne.symm db]
  exact subLen (xs:=[e,f,j]) (by simp [ef,ej,fj]) (by intro t x;simp only [List.mem_cons,List.not_mem_nil,or_false] at x;rcases x with rfl|rfl|rfl;exact d;exact h;exact k)

theorem paymentWeight (p : Valid F) (w : Window B M) (m : g ∈ altered F B M) :
    1 + (if allMixed M g then 2 else 0) ≤
      ((edges (carriers F B M)).filter (uses g)).length := by
  obtain ⟨t,c,z,l⟩ := members m
  obtain ⟨x,y,h⟩ := of_decide_eq_true z
  have z1 : val g ∈ eqn g := by simp [eqn]
  by_cases u : g.1 &&& M = g.1
  · obtain ⟨a,v,k,d⟩ := mixedParent p w t c (.inr rfl) (h.resolve_left (not_not.mpr u)) y
    have n : val g &&& M ≠ val g := by
      have := h.resolve_left (not_not.mpr u)
      unfold val;bv_decide
    obtain ⟨_,s,_⟩ := incident v (mix t c l n) d (by simp [eqn,k]) z1
    rw [if_neg (by simp [allMixed,u])]
    exact List.length_pos_of_mem s
  obtain ⟨a,v,k,d⟩ := mixedParent p w t c (.inl rfl) u x
  have z2 : val a ∈ eqn g := by simp [eqn,k]
  by_cases j : g.2 &&& M = g.2
  · have n : val g &&& M ≠ val g := by unfold val;bv_decide
    obtain ⟨_,s,_⟩ := incident v (mix t c l n) d z2 z1
    rw [if_neg (by simp [allMixed,j])]
    exact List.length_pos_of_mem s
  obtain ⟨b,f,e,r⟩ := mixedParent p w t c (.inr rfl) j y
  have ne : a ≠ b := by
    intro z;subst b;have h := k.symm.trans e
    apply l;unfold val;bv_decide
  have z3 : val b ∈ eqn g := by simp [eqn,e]
  split
  next z => exact threeEdges v f (mix t c l (of_decide_eq_true z).2.2) ne d r z2 z3
  obtain ⟨_,s,_⟩ := incident v f ne z2 z3
  exact List.length_pos_of_mem s

def triples (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  (altered F B M).filter (allMixed M)

theorem incidenceBound (p : Valid F) (w : Window B M) :
    (altered F B M).length + 2 * (triples F B M).length ≤ (edges (carriers F B M)).length := by
  have y (T : List Gate) (s : T ⊆ altered F B M) :
      T.length + 2 * (T.filter (allMixed M)).length ≤
        (T.map fun g => ((edges (carriers F B M)).filter (uses g)).length).sum := by
    induction T with
    | nil => simp
    | cons g T ih =>
      obtain ⟨m,n⟩ := List.cons_subset.mp s
      have a := ih n;have b := paymentWeight p w m
      rw [List.length_cons,List.filter_cons,List.map_cons,List.sum_cons]
      split <;> rename_i h <;> simp [h] at b ⊢ <;> omega
  have h : carriers F B M ⊆ F := fun _ m => (mx m).1
  have j : altered F B M ⊆ F := fun _ m => (members m).1
  have d : (altered F B M).Nodup := ((gatesND p.fr).filter _).filter _
  exact Nat.le_trans (y _ (List.Subset.refl _)) (prices p h d j)

/-- Every erased exclusive gate requires a distinct pair of mixed carriers,
    with a further pair for strictness. Fully mixed equations use three pairs. -/
theorem spillBudget (p : Least F) (w : Window B M) (r : reaches F B x)
    (n : x ∉ stage F) (a : x &&& M ≠ x) :
    let m := (carriers F B M).length
    2 * ((erased F B M).length + 1 + 2 * (triples F B M).length) + m ≤ m * m := by
  have u := displace p w r n a
  have v := incidenceBound p.valid w
  have j := edgeLength (carriers F B M)
  dsimp only
  omega

theorem rigidPair (p : Least F) (w : Window B M) (r : reaches F B x)
    (n : x ∉ stage F) (a : x &&& M ≠ x)
    (m : (carriers F B M).length ≤ 2) :
    (carriers F B M).length = 2 ∧ Pairing F B M ∧
    (altered F B M).length = 1 ∧ erased F B M = [] ∧ triples F B M = [] := by
  have t := localDependency p w r n a
  have e : (carriers F B M).length = 2 := by have := two t;omega
  have j := edgeLength (carriers F B M)
  rw [e] at j
  have y := incidenceBound p.valid w
  have z := displace p w r n a
  refine ⟨e,t.resolve_right ?_,by omega,List.length_eq_zero_iff.mp (by omega),
       List.length_eq_zero_iff.mp (by omega)⟩
  rintro ⟨a,u,b,v,g,h,d,_⟩
  have f := subLen (ys:=carriers F B M) d (by simp [u,v,h])
  simp [e] at f
#print axioms spillBudget
#print axioms rigidPair
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
