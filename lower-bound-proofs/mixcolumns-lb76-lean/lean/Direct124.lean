import ReadBirth
import CollapseBound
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


private theorem extBit124 (m : i ∈ axes8) (y : Mask) (b : y.getLsbD i) : Triple.ext y ≠ 0 := by
  have h : axes8.all (fun j => (stripe 1 ||| stripe 2 ||| stripe 4).getLsbD j) := by native_decide
  have a := List.all_eq_true.mp h _ m
  intro z
  have t : (Triple.ext y).getLsbD i := by
    rw [Triple.ext,BitVec.getLsbD_and]
    exact Bool.and_eq_true_iff.mpr ⟨b,a⟩
  rw [z] at t
  simp at t

private theorem extMember124 (m : g ∈ F) (mi : i ∈ axes8)
    (n : Seventh.incoming g) (b : (val g).getLsbD i) (e : Exterior.edge g = x) (u : x.getLsbD i) :
    x ∈ (F.filter Exterior.extEntry).map Exterior.edge := by
  refine List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,?_⟩,e⟩
  simp only [Exterior.extEntry,Bool.and_eq_true,bne_iff_ne,e]
  exact ⟨⟨n,extBit124 mi x u⟩,extBit124 mi (val g) b⟩

private theorem priorWitness (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (i : Nat) (mi : i ∈ axes8) (k : x ∈ wires F) :
    (Triple.quiet x ≠ true ∨ x ∈ primary (col 2)) → x.getLsbD i →
      ∃ a ∈ (F.filter Exterior.extEntry).map Exterior.edge, a.getLsbD i ∧ stamp F a < stamp F x := by
  apply ancestors (P := fun y => (Triple.quiet y ≠ true ∨ y ∈ primary (col 2)) → y.getLsbD i →
      ∃ a ∈ (F.filter Exterior.extEntry).map Exterior.edge, a.getLsbD i ∧ stamp F a < stamp F y) p.ok.1 _ _ k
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
        ∃ a ∈ (F.filter Exterior.extEntry).map Exterior.edge, a.getLsbD i ∧ stamp F a < stamp F y)
      (z : Triple.quiet y ≠ true) (d : y.getLsbD i) :
      ∃ a ∈ (F.filter Exterior.extEntry).map Exterior.edge, a.getLsbD i ∧ stamp F a < stamp F (val g) := by
    obtain ⟨a,h,w,j⟩ := ih (.inl z) d
    exact ⟨a,h,w,Nat.lt_trans j lt⟩
  rcases q with nq|row
  · rcases xorBit b with r|r
    · by_cases a : Triple.quiet g.1 = true
      · have k : g.1 ∈ (F.filter Exterior.extEntry).map Exterior.edge :=
          extMember124 m mi (by simp [Seventh.incoming,nq,a]) b (by simp [Exterior.edge,a]) r
        exact ⟨g.1,k,r,u⟩
      exact pass _ u left a r
    by_cases a : Triple.quiet g.2 = true
    · have f : Triple.quiet g.1 ≠ true := by
        intro z
        apply nq
        rw [Exterior.keyZero,val,Exterior.keyAdd,(Exterior.keyZero _).mp z,(Exterior.keyZero _).mp a]
        exact BitVec.xor_zero
      have k : g.2 ∈ (F.filter Exterior.extEntry).map Exterior.edge :=
        extMember124 m mi (by simp [Seventh.incoming,nq,a]) b (by simp [Exterior.edge,f]) r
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

theorem rawPrior124 (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = (F.filter Exterior.extEntry).map Exterior.edge) : priorReads F L := by
  intro i mi y m b
  have sub : primary (col 2) ⊆ outputs := by decide
  obtain ⟨a,h,r,s⟩ := priorWitness p out i mi (p.ok.2 _ (sub m)) (.inr m) b
  rw [←eq] at h
  obtain ⟨u,k,rfl⟩ := List.mem_map.mp h
  exact ⟨u,k,r,s⟩


theorem forced124 (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = (F.filter Exterior.extEntry).map Exterior.edge) (i : Nat) (mi : i ∈ axes8) :
    ∃ a ∈ atBit (pureInputs L) i, a.2.getLsbD i :=
  priorPure (rawPrior124 p out eq) i mi

#print axioms rawPrior124
#print axioms forced124
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
