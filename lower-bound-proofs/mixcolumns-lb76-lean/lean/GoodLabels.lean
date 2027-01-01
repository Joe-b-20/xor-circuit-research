import GateBasis
import GatePath
import ExitBoundary
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes Lens Triple TwoHoles
open Seventh (incoming)
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000

variable {F : List Gate} {g : Gate} {x : Mask}

private def trimmed (F : List Gate) :=
  (labels F).filter (fun w => !(primary (col 2)).contains w)

private theorem labelSource (p : Valid F) (j : x ∈ labels F) : x ∈ wires F ∧ quiet x := by
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp j
  obtain ⟨i,h⟩ := List.mem_filter.mp k
  have o := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
  unfold edge
  split
  · exact ⟨allWires p.ok.1 i (by simp [eqn]),by assumption⟩
  next no => exact ⟨allWires p.ok.1 i (by simp [eqn]),o.resolve_left no⟩

private theorem fixedQuiet (q : quiet x) : exterior x = x := by
  simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q
  unfold exterior stripe at *
  bv_decide

private theorem initialLabel : inputs.all fun x =>
    (quiet x || exterior x == 0) && !(primary (col 2)).contains x := by native_decide

private theorem inSums {L : Word} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl|m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    exact .inl (ih m)

private theorem access (i : x ∈ labels F) (q : quiet x)
    (k : (quiet x ≠ true ∨ x ∈ primary (col 2)) → exterior x ∈ Innovations.sums (trimmed F)) :
    exterior x ∈ Innovations.sums (trimmed F) := by
  by_cases m : x ∈ primary (col 2)
  · exact k (.inr m)
  rw [fixedQuiet q]
  exact inSums (List.mem_filter.mpr ⟨i,by simp [m]⟩)

theorem propagateLabels (p : Valid F) (ex : primary (col 2) ⊆ (exits2 F).map val)
    (m : x ∈ wires F) :
    (quiet x ≠ true ∨ x ∈ primary (col 2)) → exterior x ∈ Innovations.sums (trimmed F) := by
  apply ancestors (P := fun y =>
    (quiet y ≠ true ∨ y ∈ primary (col 2)) → exterior y ∈ Innovations.sums (trimmed F)) p.ok.1 _ _ m
  · intro y my _ nq
    obtain ⟨v,u⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp initialLabel _ my)
    have no : y ∉ primary (col 2) := by simpa using u
    rw [beq_iff_eq.mp ((Bool.or_eq_true_iff.mp v).resolve_left (nq.resolve_right no))]
    exact Innovations.zero _
  intro g mg a b q
  rw [show exterior (val g) = exterior g.1 ^^^ exterior g.2 by unfold exterior val;bv_decide]
  rcases q with nq|out
  · have one : quiet g.1 = true → quiet g.2 ≠ true := by
      intro m n
      apply nq
      simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at m n ⊢
      unfold val;bv_decide
    by_cases l : quiet g.1 = true
    · have w : g.1 ∈ labels F :=
        List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,by simp [incoming,nq,l]⟩,by simp [edge,l]⟩
      exact Innovations.add (access w l a) (b (.inl (one l)))
    by_cases r : quiet g.2 = true
    · have w : g.2 ∈ labels F :=
        List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,by simp [incoming,nq,r]⟩,by simp [edge,l]⟩
      exact Innovations.add (a (.inl l)) (access w r b)
    exact Innovations.add (a (.inl l)) (b (.inl r))
  obtain ⟨h,mh,eq⟩ := List.mem_map.mp (ex out)
  have d := sameGate p.fr mg (List.mem_filter.mp mh).1 eq
  subst h
  have nq : quiet g.1 ≠ true := by simpa using (Bool.and_eq_true_iff.mp (List.mem_filter.mp mh).2).2
  exact Innovations.add (a (.inl nq)) (b (.inl (by rw [← quietSame2 out];exact nq)))

/-- Deleting all column-two outputs from the recorded incoming labels still
spans the exterior of every active wire. The rank bound forbids any deletion. -/
theorem safeLabels (p : Valid F) (ex : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter Seventh.incoming).length = 15) :
    (Innovations.sums (labels F)).Nodup ∧
      ∀ x ∈ labels F, x ∈ wires F ∧ Triple.quiet x ∧ x ∉ primary (col 2) := by
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (show 0 < (primary (col 2)).length by decide)
  obtain ⟨g,q,_⟩ := List.mem_map.mp (ex m)
  have n : (labels F).length = 15 := by rw [labels,List.length_map,num]
  have k : (trimmed F).length ≤ 15 := n ▸ List.length_filter_le _ (labels F)
  obtain ⟨size,nd⟩ := ExitBasis.fromExit p q k
    (fun _ m u => propagateLabels p ex m (.inl u))
  have eq : (trimmed F).length = (labels F).length := size.trans n.symm
  have all := List.length_filter_eq_length_iff.mp eq
  have e : trimmed F = labels F := List.filter_eq_self.mpr all
  rw [e] at nd
  refine ⟨nd,?_⟩
  intro x i
  obtain ⟨w,q⟩ := labelSource p i
  exact ⟨w,q,by simpa using all x i⟩

theorem goodLabels (p : Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3])
    (r : routedCost F ≤ 96) :
    (Innovations.sums (labels F)).Nodup ∧
      ∀ x ∈ labels F, x ∈ wires F ∧ Triple.quiet x ∧ x ∉ primary (col 2) := by
  obtain ⟨_,_,_,_,_,_,_,_,ex,num,_⟩ := tight96 p l s r
  exact safeLabels p ex num

#print axioms goodLabels
end MC.Cut.Strip.Fold.Triad.Exterior
