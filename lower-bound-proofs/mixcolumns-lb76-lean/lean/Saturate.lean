import TrimAlternate
import SmallMix
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {a b c : Gate}

private theorem subprices (p : Valid F) (sub : G ⊆ F) (nd : L.Nodup) (s : L ⊆ F)
    (E : List (Gate × Gate)) (q : E ⊆ edges G) :
    (L.map fun g => (E.filter (uses g)).length).sum ≤ E.length := by
    induction E with
    | nil =>
      have a (T : List Gate) : (T.map fun _ => (0:Nat)).sum = 0 := by
        induction T <;> simp_all
      simp [a]
    | cons e E ih =>
      obtain ⟨m,t⟩ := List.cons_subset.mp q
      obtain ⟨a,b⟩ := edgeIn m
      have single : (L.filter fun g => uses g e).length ≤ 1 := by
        by_cases l : 0 < (L.filter fun g => uses g e).length
        · obtain ⟨g,z⟩ := List.exists_mem_of_length_pos l
          obtain ⟨u,d⟩ := List.mem_filter.mp z
          apply subLen (ys:=[g]) (nd.filter _)
          intro h w
          obtain ⟨v,f⟩ := List.mem_filter.mp w
          exact List.mem_singleton.mpr (pairUnique p (s v) (s u) (sub a) (sub b) f d)
        omega
      have add (T : List Gate) :
          (T.map fun g => ((e::E).filter (uses g)).length).sum =
          (T.filter fun g => uses g e).length + (T.map fun g => (E.filter (uses g)).length).sum := by
        induction T with
        | nil => rfl
        | cons g T k =>
          rw [List.map_cons,List.sum_cons,k,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
          cases v : uses g e <;> simp <;> omega
      rw [add,List.length_cons];have := ih t;omega

private theorem everyEdge (p : Valid F) (w : Window B M)
    (full : (edges (carriers F B M)).length ≤ (altered F B M).length)
    {e : Gate × Gate} (m : e ∈ edges (carriers F B M)) : ∃ g ∈ altered F B M, uses g e := by
  apply Classical.byContradiction;intro no
  let E := (edges (carriers F B M)).filter (fun j => j != e)
  have sub : carriers F B M ⊆ F := fun _ i => (mx i).1
  have inc : altered F B M ⊆ F := fun _ i => (members i).1
  have nd : (altered F B M).Nodup := ((gatesND p.fr).filter _).filter _
  have bound := subprices p sub nd inc E (fun _ i => (List.mem_filter.mp i).1)
  have cut : E.length < (edges (carriers F B M)).length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨e,m,by simp⟩
  have each (g) (i : g ∈ altered F B M) : 1 ≤ (E.filter (uses g)).length := by
    have a := paymentWeight p w i
    have z : E.filter (uses g) = (edges (carriers F B M)).filter (uses g) := by
      unfold E;rw [List.filter_filter]
      apply List.filter_congr
      intro j _
      by_cases u : j = e
      · subst j
        have v : ¬uses g e := fun d => no ⟨g,i,d⟩
        simp [v]
      simp [u]
    rw [z];omega
  have many (H : List Gate) (s : H ⊆ altered F B M) :
      H.length ≤ (H.map fun g => (E.filter (uses g)).length).sum := by
    induction H with
    | nil => simp
    | cons g H ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      have j := ih b
      have := each _ a
      rw [List.length_cons,List.map_cons,List.sum_cons];omega
  have := many _ (List.Subset.refl _)
  omega

def Linked (F : List Gate) (M : Mask) (a b : Gate) :=
  ext M a = ext M b ∧
    (Child a b ∨ Child b a ∨ ∃ g ∈ F, EitherGate g (val a) (val b))

private theorem payLink (p : Valid F) (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (ne : a ≠ b) (g : Gate) (m : g ∈ altered F B M) (u : val a ∈ eqn g)
    (v : val b ∈ eqn g) (n : ¬ allMixed M g) : Linked F M a b := by
  have t := (members m).1
  have neq : val a ≠ val b := fun e => ne (sameGate p.fr (mx mb).1 (mx ma).1 e)
  have da := (mx ma).2.2.2
  have db := (mx mb).2.2.2
  have eq : ext M a = ext M b := by
    simp only [allMixed,decide_eq_true_eq] at n
    simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at u v
    unfold ext at *
    unfold val at *
    bv_decide
  refine ⟨eq,?_⟩
  by_cases h : g = a
  · subst g
    exact .inr (.inl (by simpa [eqn,Child,Ne.symm neq] using v))
  by_cases j : g = b
  · subst g
    exact .inl (by simpa [eqn,Child,neq] using u)
  have r : val a ≠ val g := fun f => h (sameGate p.fr (mx ma).1 t f.symm)
  have s : val b ≠ val g := fun f => j (sameGate p.fr (mx mb).1 t f.symm)
  right;right;refine ⟨g,t,?_⟩
  simp [eqn,r,s] at u v
  unfold EitherGate
  grind

theorem saturationLinks (p : Valid F) (w : Window B M)
    (full : (edges (carriers F B M)).length ≤ (altered F B M).length)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M) (ne : a ≠ b) : Linked F M a b := by
  have h := incidenceBound p w
  have no (g) (m : g ∈ altered F B M) : ¬ allMixed M g := by
    intro j
    have d : g ∈ triples F B M := List.mem_filter.mpr ⟨m,j⟩
    have := List.length_pos_of_mem d;omega
  rcases memberEdge ma mb ne with i|i
  · obtain ⟨g,m,k⟩ := everyEdge p w full i
    obtain ⟨_,u,v⟩ := of_decide_eq_true k
    exact payLink p ma mb ne g m u v (no g m)
  obtain ⟨g,m,k⟩ := everyEdge p w full i
  obtain ⟨_,v,u⟩ := of_decide_eq_true k
  exact payLink p ma mb ne g m u v (no g m)

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
