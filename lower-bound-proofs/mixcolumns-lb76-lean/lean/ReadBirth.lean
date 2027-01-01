import ReadCost
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

private theorem xorBit {x y : Mask} (h : (x ^^^ y).getLsbD i) :
    x.getLsbD i ∨ y.getLsbD i := by
  rw [BitVec.getLsbD_xor] at h
  cases a : x.getLsbD i <;> cases b : y.getLsbD i <;> simp_all

/-- Bits at a column-2 output must have crossed an incoming edge earlier. -/
def priorReads (F : List Gate) (L : List (Nib × Mask)) : Prop :=
  ∀ i ∈ axes8, ∀ x ∈ primary (col 2), x.getLsbD i →
    ∃ a ∈ L, a.2.getLsbD i ∧ stamp F a.2 < stamp F x

private theorem priorWitness (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (i : Nat) (mi : i ∈ axes8) (k : x ∈ wires F) :
    (Triple.quiet x ≠ true ∨ x ∈ primary (col 2)) → x.getLsbD i →
      ∃ a ∈ Exterior.labels F, a.getLsbD i ∧ stamp F a < stamp F x := by
  apply ancestors (P := fun y => (Triple.quiet y ≠ true ∨ y ∈ primary (col 2)) → y.getLsbD i →
      ∃ a ∈ Exterior.labels F, a.getLsbD i ∧ stamp F a < stamp F y) p.ok.1 _ _ k
  · intro y my _ q b
    have t : axes8.all (fun j => inputs.all fun z =>
        !z.getLsbD j || (Triple.quiet z && !(primary (col 2)).contains z)) := by native_decide
    have s : Triple.quiet y ∧ y ∉ primary (col 2) := by
      simpa [b] using List.all_eq_true.mp (List.all_eq_true.mp t _ mi) _ my
    exact False.elim (s.2 (q.resolve_left (not_not.mpr s.1)))
  intro g m left right q b
  obtain ⟨u,v⟩ := stampEarly p.ok.1 p.fr m
  have pass (y : Mask) (lt : stamp F y < stamp F (val g))
      (ih : (Triple.quiet y ≠ true ∨ y ∈ primary (col 2)) → y.getLsbD i →
        ∃ a ∈ Exterior.labels F, a.getLsbD i ∧ stamp F a < stamp F y)
      (z : Triple.quiet y ≠ true) (d : y.getLsbD i) :
      ∃ a ∈ Exterior.labels F, a.getLsbD i ∧ stamp F a < stamp F (val g) := by
    obtain ⟨a,h,w,j⟩ := ih (.inl z) d
    exact ⟨a,h,w,Nat.lt_trans j lt⟩
  rcases q with nq|row
  · rcases xorBit b with r|r
    · by_cases a : Triple.quiet g.1 = true
      · have k : g.1 ∈ Exterior.labels F :=
          List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,by simp [Seventh.incoming,nq,a]⟩,by simp [Exterior.edge,a]⟩
        exact ⟨g.1,k,r,u⟩
      exact pass _ u left a r
    by_cases a : Triple.quiet g.2 = true
    · have f : Triple.quiet g.1 ≠ true := by
        intro z
        apply nq
        rw [Exterior.keyZero,val,Exterior.keyAdd,(Exterior.keyZero _).mp z,(Exterior.keyZero _).mp a]
        exact BitVec.xor_zero
      have k : g.2 ∈ Exterior.labels F :=
        List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,by simp [Seventh.incoming,nq,a]⟩,by simp [Exterior.edge,f]⟩
      exact ⟨g.2,k,r,v⟩
    exact pass _ v right a r
  obtain ⟨h,mh,eq⟩ := List.mem_map.mp (out row)
  have d := sameGate p.fr m (List.mem_filter.mp mh).1 eq
  subst h
  have nq : Triple.quiet g.1 ≠ true := by
    simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp mh).2).2
  rcases xorBit b with r|r
  · exact pass _ u left nq r
  exact pass _ v right (by rw [←quietSame2 row];exact nq) r

theorem rawPrior (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = Exterior.labels F) : priorReads F L := by
  intro i mi y m b
  have sub : primary (col 2) ⊆ outputs := by decide
  obtain ⟨a,h,r,s⟩ := priorWitness p out i mi (p.ok.2 _ (sub m)) (.inr m) b
  rw [←eq] at h
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp h
  exact ⟨u,k,r,s⟩

theorem pushPrior (p : Valid F) (k : g ∈ F) (h : priorReads F L) :
    priorReads F (pushBoth g L) := by
  intro i mi y m b
  obtain ⟨a,w,r,s⟩ := h i mi y m b
  by_cases eq : a.2 = val g
  · rw [eq] at r s
    obtain ⟨u,v⟩ := stampEarly p.ok.1 p.fr k
    rcases xorBit r with j|j
    · exact ⟨_,List.mem_cons_self,j,Nat.lt_trans u s⟩
    exact ⟨_,List.mem_cons_of_mem _ List.mem_cons_self,j,Nat.lt_trans v s⟩
  exact ⟨a,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_filter.mpr
      ⟨w,bne_iff_ne.mpr eq⟩)),r,s⟩

private theorem priorDescent (h : priorReads F L) (i : Nat) (mi : i ∈ axes8)
    (x : Mask) (m : x ∈ primary (col 2)) (b : x.getLsbD i) :
    ∃ a ∈ L, a.2.getLsbD i ∧ a.2 ∉ primary (col 2) := by
  obtain ⟨a,k,r,s⟩ := h i mi x m b
  by_cases c : a.2 ∈ primary (col 2)
  · exact priorDescent h i mi a.2 c r
  exact ⟨a,k,r,c⟩
termination_by stamp F x

theorem priorPure (h : priorReads F L) (i : Nat) (mi : i ∈ axes8) :
    ∃ a ∈ atBit (pureInputs L) i, a.2.getLsbD i := by
  have all : axes8.all (fun j => (primary (col 2)).any fun y => y.getLsbD j) := by native_decide
  obtain ⟨y,m,b⟩ := List.any_eq_true.mp (List.all_eq_true.mp all _ mi)
  obtain ⟨a,k,r,s⟩ := priorDescent h i mi y m b
  have t : a ∈ atBit L i := List.mem_filter.mpr ⟨k,r⟩
  rw [←filteredEq _ _ mi] at t
  exact ⟨a,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨(List.mem_filter.mp t).1,by simp [s]⟩,r⟩,r⟩

#print axioms priorPure
#print axioms rawPrior
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
