import TrailPrune
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {P : Bundle.Plan} {I J : Word} {f : Nat → Gate → Gate}

theorem fewer (w : x ∈ G.map val) (b : Gate → Gate) : (prune x b G).length < G.length := by
  rw [prune,List.length_map]
  induction G with
  | nil => contradiction
  | cons g G ih =>
    rw [List.filter_cons,List.length_cons]
    by_cases e : val g = x
    · rw [if_neg (by simp [e])]
      exact Nat.lt_succ_of_le (List.length_filter_le _ _)
    have l := ih ((List.mem_cons.mp w).resolve_left (Ne.symm e))
    split <;> try rw [List.length_cons]
    all_goals omega

theorem strictlyLess (f g : Rate) (L : List Nat) (v : ∀ j, f j ≤ g j)
    (a : i ∈ L) (b : f i < g i) : (L.map f).sum < (L.map g).sum := by
  have k (S : List Nat) : (S.map f).sum ≤ (S.map g).sum := by
    induction S with
    | nil => exact Nat.le_refl _
    | cons j S ih => exact Nat.add_le_add (v j) ih
  induction L with
  | nil => contradiction
  | cons j L ih =>
    rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp a with rfl|a
    · exact Nat.add_lt_add_of_lt_of_le b (k L)
    exact Nat.add_lt_add_of_le_of_lt (v j) (ih a)

theorem witnessRun (s : i ∈ positions) (v : x ∈ Bundle.stock P i) (n : x ≠ 0)
    (o : x ∉ stage P.root) : ∃ j ∈ positions, x ∈ (P.run j).map val := by
  rcases List.mem_append.mp v with a|a
  · exact ⟨_,s,a⟩
  have y := (List.mem_append.mp ((List.mem_cons.mp a).resolve_left n)).resolve_left o
  rw [Bundle.carry] at y;split at y
  next d => exact ⟨_,(prevPlain d).2,(List.mem_append.mp (List.mem_filter.mp y).1).resolve_right o⟩
  contradiction

theorem indispensable (p : Bundle.Valid P) (c : Bundle.totalCost P ≤ 88)
    (s : i ∈ positions) (v : x ∈ Bundle.stock P i) (n : x ≠ 0) (o : x ∉ stage P.root)
    (e : RewritePlan P x f) :
    ∃ j ∈ positions, x ∈ primary (col j) := by
  apply Classical.byContradiction;intro u
  obtain ⟨j,a,y⟩ := witnessRun s v n o
  have h := Bundle.cost88 (reduceValid p e (fun i m k => u ⟨i,m,k⟩))
  have noninc (i) : Bundle.size (reduced P x f) i ≤ Bundle.size P i := by
    simp only [Bundle.size,reduced,prune,List.length_map]
    exact List.length_filter_le _ _
  have k := strictlyLess _ _ _ noninc a (fewer y (f j))
  rw [Bundle.totalCost] at c h
  change 88 ≤ kept P.root + _ at h
  omega

end
end MC.Cut.Strip.Trail
