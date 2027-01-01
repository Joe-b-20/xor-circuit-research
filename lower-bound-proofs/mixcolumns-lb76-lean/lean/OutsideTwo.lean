import QuietDouble
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open LowFacts MC.MixedCheck
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate} {g d : Gate} {x y z : Mask}

private theorem fixedPool3 (p : Valid F) (s : Plan88 F) (n : (F.filter pure2).length ≤ 3) :
    ∃ a : V, ((F.filter pure2).length ≤ 2 → a = 0) ∧
      ∀ x ∈ wires F, seeAt 2 x = x → code2 x ∈ MC.MixedCheck.seeds ++ (a :: MC.MixedCheck.goals) := by
  have := earlyTwo p s
  have := split2 F
  obtain ⟨d,h⟩ := oneGate (F.filter spill2) (by omega)
  let a := if (F.filter pure2).length ≤ 2 then (0 : V) else code2 (val d)
  refine ⟨a,fun v => if_pos v,?_⟩
  intro x m eq
  by_cases i : code2 x ∈ MC.MixedCheck.seeds
  · exact List.mem_append_left _ i
  apply List.mem_append_right
  by_cases o : x ∈ primary (col 2)
  · exact List.mem_cons_of_mem _ (List.contains_iff_mem.mp
      (List.all_eq_true.mp (show (primary (col 2)).all (fun x => MC.MixedCheck.goals.contains (code2 x))
        by native_decide) _ o))
  have out : x ∉ inputs := fun t => i (List.contains_iff_mem.mp (List.all_eq_true.mp
    (show inputs.all (fun x => MC.MixedCheck.seeds.contains (code2 x)) by native_decide) _ t))
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right out)
  have ne : val g ≠ 0 := fun v => i (by rw [v];decide)
  have b1 : spill2 g := by
    simp [spill2,i,pure2,TwoHoles.aux2,eq,o,Triple.quiet,Triple.act,Triple.high,TwoHoles.in12]
    rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at eq
    unfold stripe at eq ⊢
    bv_decide
  have mem : g ∈ F.filter spill2 := List.mem_filter.mpr ⟨u,b1⟩
  have := List.length_pos_of_mem mem
  exact List.mem_cons.mpr (.inl (by rw [h g mem];exact (if_neg (by omega)).symm))

theorem forcedOutside2 (p : Valid F) (s : Plan88 F) (l : (F.filter pure2).length ≤ 2)
    (m : g ∈ F) (v : val g ∈ primary (col 2)) :
    seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2 := by
  obtain ⟨a,e,Q⟩ := fixedPool3 p s (by omega)
  rw [e l] at Q
  have t := of_decide_eq_true (List.all_eq_true.mp (show (primary (col 2)).all (fun t =>
    decide (seeAt 2 t = t ∧ code2 t ∈ MC.MixedCheck.goals)) by native_decide) _ v)
  have n : ¬(seeAt 2 g.1 = g.1 ∧ seeAt 2 g.2 = g.2) := by
    rintro ⟨a,b⟩
    obtain ⟨u,w⟩ := Flow.parents p m
    have h : ∀ x ∈ MC.MixedCheck.seeds ++ (0::MC.MixedCheck.goals), ∀ y ∈ MC.MixedCheck.seeds ++ (0::MC.MixedCheck.goals),
        x ^^^ y ∉ MC.MixedCheck.goals ∨ x = 0 ∨ y = 0 := by native_decide
    have r := h _ (Q _ u a) _ (Q _ w b)
    have c : code2 g.1 ^^^ code2 g.2 = code2 (val g) := by unfold code2 val nib;bv_decide
    have z : code2 g.1 = 0 ∨ code2 g.2 = 0 := r.resolve_left (by rw [c];exact not_not.mpr t.2)
    obtain ⟨l,r⟩ := Core.Trim.stampEarly p.ok.1 p.fr m
    have f : g.1 = val g ∨ g.2 = val g := by
      simp only [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide,stripe,code2,nib,val] at a b z ⊢
      bv_decide
    rcases f with f|f
    · exact Nat.lt_irrefl _ (f ▸ l)
    exact Nat.lt_irrefl _ (f ▸ r)
  have e := t.1
  simp only [seeAt,val] at n e ⊢;bv_decide

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
