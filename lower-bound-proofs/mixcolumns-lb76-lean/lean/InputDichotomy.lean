import OneAuxInputs
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
open MC.Innovations (sums)
noncomputable section
variable {i j : Nat}

/-- Removing even one label destroys the span in the rank-tight case. -/
theorem indispensableLabel (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (j : x ∈ labels F) :
    x ∉ sums ((labels F).filter (· != x)) := by
  intro m
  have k : (labels F).length = 15 := by rw [labels,List.length_map,num]
  obtain ⟨h,mh⟩ := List.exists_mem_of_length_pos (existsExit out)
  have span : sums ((labels F).filter fun z => !(primary (col 2)).contains z) ⊆
      sums ((labels F).filter (· != x)) := by
    apply Innovations.included
    intro y a
    by_cases t : y = x
    · exact t.symm ▸ m
    exact sumsContains (List.mem_filter.mpr ⟨(List.mem_filter.mp a).1,bne_iff_ne.mpr t⟩)
  obtain ⟨len,_⟩ := ExitBasis.fromExit p mh (L := (labels F).filter (· != x))
    (by rw [←k]; exact List.length_filter_le _ _)
    (fun _ mx u => span (propagateLabels p out mx (.inl u)))
  exact (bne_iff_ne.mp (List.length_filter_eq_length_iff.mp (len.trans k.symm) _ j)) rfl

def inside12 (x : Mask) := x ∈ axes8.map MC.unit ∨ x ∈ primary (col 2)

def plain12 (x : Mask) := inside12 x ∨ x &&& in12 = 0

private theorem parentIsPlain (one : F.filter aux2 = [g]) (w : x ∈ wires F)
    (q : quiet x) (e : stamp F x < stamp F (val g)) : plain12 x := by
  by_cases z : x &&& in12 = 0
  · exact .inr z
  left
  rcases List.mem_append.mp w with u|u
  · obtain ⟨a,m,rfl⟩ := List.mem_map.mp u
    by_cases h : val a ∈ primary (col 2)
    · exact .inr h
    have aux : aux2 a := by simp [aux2,q,h];exact z
    have k : a ∈ F.filter aux2 := List.mem_filter.mpr ⟨m,aux⟩
    rw [one] at k
    rw [List.mem_singleton.mp k] at e
    exact False.elim (Nat.lt_irrefl _ e)
  have t : inputs.all fun y => y &&& in12 == 0 || (axes8.map MC.unit).contains y :=
    by native_decide
  exact .inl (List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp
    (List.all_eq_true.mp t _ u)).resolve_left (fun a => z (beq_iff_eq.mp a))))

private theorem insideSpan (sub : axes8.map MC.unit ⊆ R)
    (u : inside12 x) : x ∈ sums R := by
  rcases u with u|u
  · exact sumsContains (sub u)
  have t : primary (col 2) ⊆ sums (axes8.map MC.unit) := by native_decide
  exact Innovations.included (fun _ m => sumsContains (sub m)) (t u)

private theorem allUnitsOutside (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15)
    (m : g ∈ F) (j : val g ∈ labels F) (ax : aux2 g)
    (left : plain12 g.1) (right : plain12 g.2) (all : ∀ i ∈ axes8, MC.unit i ∈ labels F) :
    (g.1 &&& in12 = 0 ∧ inside12 g.2) ∨ (g.2 &&& in12 = 0 ∧ inside12 g.1) := by
  rcases left with l|l <;> rcases right with r|r
  · have sub : axes8.map MC.unit ⊆ (labels F).filter (· != val g) := by
      intro x mx
      have inp : axes8.map MC.unit ⊆ inputs := by decide
      have e := (List.nodup_append.mp (MC.Dual.wiresND p.fr)).2.2
        _ (List.mem_map_of_mem m) _ (inp mx)
      obtain ⟨i,mi,rfl⟩ := List.mem_map.mp mx
      exact List.mem_filter.mpr ⟨all _ mi,bne_iff_ne.mpr e.symm⟩
    exact False.elim (indispensableLabel p out num j
      (Innovations.add (insideSpan sub l) (insideSpan sub r)))
  · exact .inr ⟨r,l⟩
  · exact .inl ⟨l,r⟩
  have nonzero := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ax).1).2
  apply False.elim
  apply nonzero
  unfold val;bv_decide

private theorem parentMustBeInput (p : Valid F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (one : F.filter aux2 = [g])
    (mi : i ∈ axes8) (miss : MC.unit i ∉ labels F) (plain : plain12 x)
    (lt : stamp F x < stamp F (val g)) (b : x.getLsbD i) : x = MC.unit i := by
  rcases plain with (a|a)|a
  · have t : axes8.all fun j => (axes8.map MC.unit).all fun y =>
        !y.getLsbD j || y == MC.unit j := by native_decide
    simpa [b] using List.all_eq_true.mp (List.all_eq_true.mp t _ mi) _ a
  · have prior := rawPrior p out (L := (labels F).map fun y => ((0:Nib),y))
      (by simp [List.map_map,Function.comp_def])
    obtain ⟨z,m,h,s⟩ := prior i mi x a b
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp m
    have t := (onlyUnitOrAux p out num one mi k h).resolve_left (fun eq => miss (eq ▸ k))
    change stamp F y < stamp F x at s
    rw [t] at s
    omega
  have t := List.all_eq_true.mp (show axes8.all (fun j => in12.getLsbD j) by native_decide) _ mi
  have v := congrArg (fun a : Mask => a.getLsbD i) a
  simp [t,b] at v

/-- A used ordinary auxiliary may replace one unit, or import an exterior
    component from outside the two stripes. These cases cover all possible
    configurations of the two auxiliary operands. -/
def mixedInputCase (F : List Gate) (g : Gate) : Prop :=
  F.filter aux2 = [g] ∧ val g ∈ labels F ∧ quiet g.1 ∧ quiet g.2 ∧
  plain12 g.1 ∧ plain12 g.2 ∧
  ((∀ i ∈ axes8, MC.unit i ∈ labels F) ∧
      ((g.1 &&& in12 = 0 ∧ inside12 g.2) ∨ (g.2 &&& in12 = 0 ∧ inside12 g.1)) ∨
    ∃ i ∈ axes8, MC.unit i ∉ labels F ∧ (∀ j ∈ axes8, j ≠ i → MC.unit j ∈ labels F) ∧
      ((g.1 = MC.unit i ∧ ¬g.2.getLsbD i) ∨ (g.2 = MC.unit i ∧ ¬g.1.getLsbD i)) ∧
      (∀ x ∈ labels F, x.getLsbD i ↔ x = val g))

theorem classifyMixedInput (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (one : F.filter aux2 = [g])
    (j : val g ∈ labels F) : mixedInputCase F g := by
  obtain ⟨m,ax⟩ := List.mem_filter.mp (show g ∈ F.filter aux2 by rw [one];simp)
  have l : quiet g.1 := Classical.byContradiction (fun a =>
    noCancelledLabel p (existsExit out) num m a j)
  have r : quiet g.2 := by
    have q := (labelQuiet p j).2
    simp only [keyZero,val,keyAdd,(keyZero _).mp l] at q
    rw [keyZero]
    bv_decide
  obtain ⟨a,b⟩ := stampEarly p.ok.1 p.fr m
  obtain ⟨c,d⟩ := Flow.parents p m
  have u := parentIsPlain one c l a
  have v := parentIsPlain one d r b
  refine ⟨one,j,l,r,u,v,?_⟩
  by_cases all : ∀ i ∈ axes8, MC.unit i ∈ labels F
  · exact .inl ⟨all,allUnitsOutside p out num m j ax u v all⟩
  right
  obtain ⟨i,w⟩ := Classical.not_forall.mp all
  have mi := Classical.byContradiction (fun n => w (fun k => False.elim (n k)))
  have miss : MC.unit i ∉ labels F := fun s => w (fun _ => s)
  have only (x : Mask) (k : x ∈ labels F) (b : x.getLsbD i) : x = val g :=
    (onlyUnitOrAux p out num one mi k b).resolve_left (fun e => miss (e ▸ k))
  obtain ⟨x,k,t⟩ := inputBitAppears p out mi
  have z : (val g).getLsbD i := (only x k t) ▸ t
  refine ⟨i,mi,miss,fun j mj n => Classical.byContradiction
    (fun m => n (oneMissing p out num one mj mi m miss)),?_,
    fun y h => ⟨only y h,fun e => e.symm ▸ z⟩⟩
  rw [val,BitVec.getLsbD_xor] at z
  cases s : g.1.getLsbD i <;> cases t : g.2.getLsbD i <;> simp [s,t] at z
  · exact .inr ⟨parentMustBeInput p out num one mi miss v b t,by simp⟩
  exact .inl ⟨parentMustBeInput p out num one mi miss u a s,by simp⟩

#print axioms classifyMixedInput

theorem inputDichotomy (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (cap : (F.filter aux2).length ≤ 1) :
    (∀ g ∈ F.filter aux2, val g ∉ labels F) ∨ ∃ g, mixedInputCase F g := by
  by_cases h : ∃ g ∈ F.filter aux2, val g ∈ labels F
  · right
    obtain ⟨g,m,k⟩ := h
    have := List.length_pos_of_mem m
    obtain ⟨a,t⟩ := List.length_eq_one_iff.mp (show (F.filter aux2).length = 1 by omega)
    rw [t] at m
    rw [←List.mem_singleton.mp m] at t
    exact ⟨g,classifyMixedInput p out num t k⟩
  exact .inl fun _ m k => h ⟨_,m,k⟩

/-- At fifteen entries and at most one auxiliary, either the unit inputs
    occur uniquely, or one ordinary auxiliary accounts for every exception. -/
theorem uniqueOrMixedInput (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (cap : (F.filter aux2).length ≤ 1) :
    ((∀ i ∈ axes8, ∃ g ∈ F.filter incoming, edge g = MC.unit i ∧ (edge g).getLsbD i ∧
        ∀ h ∈ F.filter incoming, (edge h).getLsbD i → h = g) ∧
      ∀ L : List (Nib × Mask), L.map Prod.snd = labels F → ∀ i ∈ axes8,
        TwoHoles.reads (atBit L i) ∈ L.map Prod.fst) ∨ ∃ g, mixedInputCase F g := by
  rcases inputDichotomy p out num cap with h|h
  · exact .inl ⟨uniqueInputAvoid p out num h,fun _ => exactReadsMemAvoid p out num h⟩
  exact .inr h

#print axioms uniqueOrMixedInput
end
end MC.Cut.Strip.Fold.Triad.Exterior
