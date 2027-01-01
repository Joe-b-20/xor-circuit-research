import StrikePrice
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Strike
open MC.Innovations (sums)
variable {V : Mask → Prop} {f : Mask → Mask} {D W I : Word}
open Spill
variable {a b c : Gate} {M : Mask}

def incidentCount (A : List Gate) (g : Gate) :=
  (A.filter fun a => decide (val a ∈ eqn g)).length

theorem incidenceWeight (p : Valid F) (w : Window B M) (m : g ∈ altered F B M) :
    2 + (if allMixed M g then 1 else 0) ≤ incidentCount (carriers F B M) g := by
  obtain ⟨t,c,z,l⟩ := members m
  unfold incidentCount
  split
  next h =>
    obtain ⟨x,y,_⟩ := of_decide_eq_true z
    obtain ⟨u,v,k⟩ := of_decide_eq_true h
    obtain ⟨a,r,e,d⟩ := mixedParent p w t c (.inl rfl) u x
    obtain ⟨b,s,f,j⟩ := mixedParent p w t c (.inr rfl) v y
    have n : a ≠ b := by
      intro i;subst b;have := e.symm.trans f
      apply l;unfold val;bv_decide
    apply subLen (xs:=[a,b,g]) (by simp [n,d,j])
    intro h mh
    rcases List.mem_cons.mp mh with rfl|mh
    · exact List.mem_filter.mpr ⟨r,by simp [e,eqn]⟩
    rcases List.mem_cons.mp mh with rfl|mh
    · exact List.mem_filter.mpr ⟨s,by simp [f,eqn]⟩
    have hg := List.mem_singleton.mp mh
    subst h
    exact List.mem_filter.mpr ⟨mix t c l k,by simp [eqn]⟩
  obtain ⟨a,u,b,v,j⟩ := paymentPair p w t c z l
  obtain ⟨n,r,s⟩ := of_decide_eq_true j
  apply subLen (xs:=[a,b]) (by simp [n])
  exact List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨u,decide_eq_true r⟩,
    List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨v,decide_eq_true s⟩,by simp⟩⟩

theorem orderSwap (A G : List Gate) :
    (A.map (fun a => (G.filter fun g => decide (val a ∈ eqn g)).length)).sum =
    (G.map (incidentCount A)).sum := by
  induction G with
  | nil => induction A <;> simp_all
  | cons g G ih =>
    rw [List.map_cons,List.sum_cons,←ih]
    clear ih
    induction A with
    | nil => simp [incidentCount]
    | cons a A ih =>
      unfold incidentCount at *
      rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
      split <;> simp only [List.length_cons] <;> omega

theorem lowered (p : Valid F) (w : Window B M) :
    2 * (altered F B M).length + (Spill.triples F B M).length ≤
      ((carriers F B M).map fun a => (touching F B M a).length).sum := by
  unfold touching Spill.triples
  rw [orderSwap]
  suffices ∀ G : List Gate, G ⊆ altered F B M →
      2 * G.length + (G.filter (allMixed M)).length ≤
        (G.map (incidentCount (carriers F B M))).sum from this _ (List.Subset.refl _)
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    intro s
    obtain ⟨m,n⟩ := List.cons_subset.mp s
    have a := ih n
    have b := incidenceWeight p w m
    rw [List.length_cons,List.filter_cons,List.map_cons,List.sum_cons]
    split <;> rename_i h <;> simp [h] at b ⊢ <;> omega

def demand (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  ((carriers F B M).map (fun a => (Spill.readers F B (val a)).length)).sum

theorem total (p : Least F) (w : Window B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M))) :
    let m := (carriers F B M).length
    demand F B M + 2 * (altered F B M).length + (Spill.triples F B M).length ≤
      m * (m - I.length + (purePorts F B M).length) := by
  let m := (carriers F B M).length
  let bound := m - I.length + (purePorts F B M).length
  have add (G : List Gate) (d : G ⊆ carriers F B M) :
      (G.map (fun a => (Spill.readers F B (val a)).length)).sum +
      (G.map (fun a => (touching F B M a).length)).sum ≤ G.length * bound := by
    induction G with
    | nil => simp
    | cons a G ih =>
      obtain ⟨u,v⟩ := List.cons_subset.mp d
      have a := (readerBudget p w u nd s).1
      have i := ih v
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
      have b : m - I.length + (purePorts F B M).length = bound := rfl
      unfold m at b
      omega
  have i := add _ (List.Subset.refl _)
  have v := lowered p.valid w
  dsimp only
  unfold demand
  unfold bound m at i
  omega

end Strike
end
end MC.Cut.Strip.Fold.Triad.Core
