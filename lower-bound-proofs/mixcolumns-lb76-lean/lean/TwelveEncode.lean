import TwelveRotate
namespace MC.Cut.Strip.Twelve
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 4000000
set_option maxRecDepth 19000
variable {F G : List Gate} {J : Word} {g : Gate} {x : Mask}
variable {L D : List V} {t : V → T}
def ticked (t : V → T) (x : V) := (x,t x)
def filler : Nodes := [(0,11),(0,12),(0,13),(0,14)]
def earlier (a b : V × T) := a.2 < b.2

theorem encode (h : Timed L t) (N : Nodes) (use : ∀ x ∈ L, ticked t x ∈ N)
    (only : ∀ p ∈ N, p.1 = 0 ∨ ∃ x ∈ L, p = ticked t x) : legal N := by
  apply List.all_eq_true.mpr
  intro p m
  rcases only p m with e|⟨x,u,rfl⟩
  · rw [e,show cheap 0 = true by decide];rfl
  apply Bool.or_eq_true_iff.mpr
  rcases h.reasons x u with v|⟨y,k,a,b⟩
  · exact .inl v
  right
  refine List.any_eq_true.mpr ⟨_,use y k,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true a,Bool.or_eq_true_iff.mpr ?_⟩⟩
  rcases b with q|⟨z,l,e,r⟩
  · exact .inl q
  exact .inr (List.any_eq_true.mpr ⟨_,use z l,Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true e,beq_iff_eq.mpr r⟩⟩)

theorem partition {A B : List V} (na : A.Nodup) (nb : B.Nodup) (s : A ⊆ B) :
    A.length + (B.filter fun x => !A.contains x).length = B.length := by
  have m : (B.filter A.contains).length = A.length := by
    apply Nat.le_antisymm
    · exact subLen (nb.filter _) (fun _ v => List.contains_iff_mem.mp (List.mem_filter.mp v).2)
    exact subLen na fun _ v => List.mem_filter.mpr ⟨s v,List.contains_iff_mem.mpr v⟩
  rw [←m];clear s m na nb
  induction B with
  | nil => simp
  | cons y B ih =>
    simp only [List.filter_cons]
    cases A.contains y <;> simp only [Bool.not_true,Bool.not_false,Bool.false_eq_true,
      if_true,if_false,List.length_cons] <;> omega

theorem pad (h : Timed L t) (n : L.length ≤ 11) (e : D ∈ reps) (m : D ++ fixed ⊆ L) :
    ∃ P : Nodes, P.length = 4 ∧ P.Pairwise earlier ∧ legal (P ++ (D ++ fixed).map (ticked t)) := by
  let U := D ++ fixed
  let H := L.filter fun x => !U.contains x
  let A := H.reverse.map (ticked t)
  let B := filler.take (4-A.length)
  have k := notFree _ e
  have l : 7 + H.length = L.length := by rw [← k.2.1]; exact partition k.1 h.nd m
  have d : A.length = H.length := by simp [A]
  have small (x) (a : x ∈ H) : x ∈ L := (List.mem_filter.mp a).1
  have z : filler.all (fun u => u.1 == 0 && decide (11 ≤ u.2.toNat)) := by native_decide
  have b (p) (u : p ∈ B) := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp z p (List.mem_of_mem_take u))
  refine ⟨A ++ B,?_,?_,?_⟩
  · rw [List.length_append,show B.length = min (4-A.length) 4 from List.length_take];omega
  · apply List.pairwise_append.mpr
    refine ⟨?_,?_,?_⟩
    · rw [List.pairwise_map,List.pairwise_reverse]
      exact h.order.filter _
    · have y : filler.Pairwise earlier := by
        simp [filler,List.pairwise_cons,earlier] <;> decide
      exact y.take
    intro p v q u
    obtain ⟨x,a,rfl⟩ := List.mem_map.mp v
    have r := h.range _ (small x (List.mem_reverse.mp a))
    have y := of_decide_eq_true (b q u).2
    exact BitVec.lt_def.mpr (show (t x).toNat < q.2.toNat by omega)
  apply encode h
  · intro x u
    by_cases y : x ∈ U
    · exact List.mem_append.mpr (.inr (List.mem_map_of_mem y))
    exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_map_of_mem (List.mem_reverse.mpr (List.mem_filter.mpr ⟨u,by simp [y]⟩))))))
  intro p v
  rcases List.mem_append.mp v with r|r
  · rcases List.mem_append.mp r with y|y
    · obtain ⟨x,u,rfl⟩ := List.mem_map.mp y
      exact .inr ⟨x,small _ (List.mem_reverse.mp u),rfl⟩
    exact .inl (beq_iff_eq.mp (b _ y).1)
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp r
  exact .inr ⟨x,m u,rfl⟩

end MC.Cut.Strip.Twelve
