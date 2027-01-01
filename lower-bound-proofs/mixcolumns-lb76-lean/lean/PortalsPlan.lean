import PortalsLoan
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}

theorem Profile.make (q : Profile F r s t D) (b : Bank F H r s t) :
    ∃ P : Bundle.Plan, P.root = H ∧ Bundle.Valid P ∧
      ∀ i ∈ positions, Bundle.size P i ≤ rate F H r s t i := by
  obtain ⟨P,e,a,h⟩ := q.beginPlan b
  subst H
  have aux (i : Nat) : ∃ G, (¬dropHigh i → G = P.run i) ∧
      (i ∈ positions → Made F P.root r s t D i (Bundle.supply P i) G) := by
    by_cases k : i ∈ positions ∧ dropHigh i
    · obtain ⟨v,d⟩ := k
      by_cases o : dark r s t i
      · have j := darkDown q.fault.left q.fault.right d o
        have y : Bundle.supply P i = Bundle.supply (model F P.root) i := by
          simp only [Bundle.supply,Bundle.carry,if_pos d,Bundle.direct,a _ j];rfl
        exact ⟨_,fun l => (l d).elim,fun _ => y.symm ▸ q.paint b v o⟩
      obtain ⟨n,m⟩ := prevPlain d
      obtain ⟨K,z⟩ := q.lit b v o (starters P i) (q.lend v o d (h _ m n))
      exact ⟨K,fun l => (l d).elim,fun _ => z⟩
    exact ⟨_,fun _ => rfl,fun v => h i v (fun l => k ⟨v,l⟩)⟩
  let Q : Bundle.Plan := ⟨P.root,fun i => Classical.choose (aux i)⟩
  have ok (i) (v : i ∈ positions) :
      Made F P.root r s t D i (Bundle.supply Q i) (Q.run i) := by
    have y : Bundle.supply Q i = Bundle.supply P i := by
      by_cases d : dropHigh i
      · have e : Q.run (i-1) = P.run (i-1) := (Classical.choose_spec (aux _)).1 (prevPlain d).1
        simp only [Bundle.supply,Bundle.carry,if_pos d,Bundle.direct,e];rfl
      rw [Bundle.plain _ d,Bundle.plain _ d]
    rw [y];exact (Classical.choose_spec (aux i)).2 v
  exact ⟨Q,rfl,⟨b.pool.wf,b.pool.fr,fun i v => (ok i v).ready,fun i v => (ok i v).out⟩,
    fun i v => (ok i v).price⟩

def spent (F : List Gate) (b : Nat → Gate → Bool) :=
  ((Lens.slots F).filter fun w => b w.1 w.2).length

theorem Bank.rebate (b : Bank F H r s t) :
    kept H + spent F (tax F H (shade r s t)) ≤
      kept F + spent F (active F (shade r s t)) := by
  have h := b.pool.cost
  have k (f : Nat → Gate → Bool) : routedCost F = kept F + spent F f + Lens.saving F f := by
    rw [spent,Lens.count];exact Lens.bill _ _
  have := k (tax F H (shade r s t));have := k (active F (shade r s t));omega

theorem Profile.price (q : Profile F r s t D) :
    88 ≤ kept F + spent F (active F (shade r s t)) + spent F (alone F r s t) + total F r s t := by
  obtain ⟨H,b⟩ := reserve q.ok r s t
  obtain ⟨P,e,v,y⟩ := q.make b
  have h := Bundle.cost88 v
  unfold Bundle.totalCost at h;rw [e] at h
  have k : (positions.map (Bundle.size P)).sum ≤
      spent F (tax F H (shade r s t)) + spent F (alone F r s t) + total F r s t := by
    rw [spent,Lens.count,spent,Lens.count,Portals.total]
    change _ ≤ (positions.map (Trail.rates F (tax F H (shade r s t)))).sum +
      (positions.map (Trail.rates F (alone F r s t))).sum + _
    suffices ∀ L : List Nat, L ⊆ positions → (L.map (Bundle.size P)).sum ≤
        (L.map (Trail.rates F (tax F H (shade r s t)))).sum +
          (L.map (Trail.rates F (alone F r s t))).sum + (L.map (allowance F r s t)).sum
      from this _ (List.Subset.refl _)
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      intro u
      obtain ⟨m,n⟩ := List.cons_subset.mp u
      have l := y j m;unfold rate at l
      have := ih n
      simp only [List.map_cons,List.sum_cons];omega
  have := b.rebate;omega

end
end MC.Cut.Strip.Portals
