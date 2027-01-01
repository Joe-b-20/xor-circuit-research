import SpecialRank
import QuietTranspose
import BeltExact

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Footprint MC.QuietTranspose
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {F T : List Gate}

/-- Restriction of a wire to the three input stripes of rows 5 and 6. -/
private def band (x : Mask) := x &&& (stripe 4 ||| stripe 5 ||| stripe 6)
private def counted (keep : Mask → Bool) (g : Gate) := keep (val g) && (band (val g) != 0)

private theorem bandAdd (g : Gate) : band (val g) = band g.1 ^^^ band g.2 := by
  unfold band val
  bv_decide

/-- If a projected parent vanishes, forward its sibling for free.
    This avoids assuming a free zero in the transposition theorem. -/
private theorem put (w : wellFormed T) (x y : Mask) (n : x ^^^ y ≠ 0)
    (a : x ≠ 0 → x ∈ wires T) (b : y ≠ 0 → y ∈ wires T) :
    ∃ U, wellFormed U ∧ U.length ≤ T.length + 1 ∧ wires T ⊆ wires U ∧
      x ^^^ y ∈ wires U := by
  by_cases hx : x = 0
  · rw [hx,show (0 : Mask) ^^^ y = y from BitVec.zero_xor] at n ⊢
    exact ⟨T,w,by omega,List.Subset.refl _,b n⟩
  by_cases hy : y = 0
  · rw [hy,show x ^^^ (0 : Mask) = x from BitVec.xor_zero]
    exact ⟨T,w,by omega,List.Subset.refl _,a hx⟩
  exact ⟨(x,y)::T,wf_cons.mpr ⟨⟨a hx,b hy⟩,w⟩,Nat.le_refl _,
    fun _ m => List.mem_cons_of_mem _ m,List.mem_cons_self⟩

private theorem reduceBand (keep : Mask → Bool) (wf : wellFormed F)
    (closed : ∀ g ∈ F, band (val g) ≠ 0 → keep (val g) →
      keep g.1 ∧ keep g.2) :
    ∃ Q, wellFormed Q ∧ Q.length ≤ (F.filter (counted keep)).length ∧
      ∀ x ∈ wires F, keep x → band x ≠ 0 → band x ∈ wires Q := by
  induction F with
  | nil =>
    refine ⟨[],rfl,Nat.le_refl _,?_⟩
    have base : inputs.all (fun x => band x == 0 || inputs.contains (band x)) := by
      native_decide
    intro x m _ nz
    exact List.contains_iff_mem.mp ((Bool.or_eq_true_iff.mp
      (List.all_eq_true.mp base _ m)).resolve_left (fun e => nz (beq_iff_eq.mp e)))
  | cons g F ih =>
    obtain ⟨⟨l,r⟩,s⟩ := wf_cons.mp wf
    obtain ⟨Q,w,n,old⟩ := ih s (fun h m => closed h (List.mem_cons_of_mem _ m))
    by_cases h : counted keep g = true
    · obtain ⟨q,d⟩ := Bool.and_eq_true_iff.mp h
      have nz := bne_iff_ne.mp d
      obtain ⟨a,b⟩ := closed _ List.mem_cons_self nz q
      rw [bandAdd] at nz
      obtain ⟨U,u,k,sub,new⟩ := put w _ _ nz (old _ l a) (old _ r b)
      rw [List.filter_cons_of_pos h,List.length_cons]
      refine ⟨U,u,by omega,?_⟩
      intro x m e f
      rcases List.mem_cons.mp m with rfl|v
      · rwa [bandAdd]
      exact sub (old _ v e f)
    rw [List.filter_cons_of_neg h]
    refine ⟨Q,w,n,?_⟩
    intro x m e f
    rcases List.mem_cons.mp m with rfl|v
    · exact (h (Bool.and_eq_true_iff.mpr ⟨e,bne_iff_ne.mpr f⟩)).elim
    exact old _ v e f

private def low8 (x : Mask) : Belt.Val := x.truncate 8
private def toBelt (g : Gate) := (low8 g.1,low8 g.2)
private def memory (T : List Gate) := T.map (fun g => low8 (val g)) ++ Belt.basis

private theorem available {x : Mask} (m : x ∈ wires T) : low8 x ∈ memory T := by
  rcases List.mem_append.mp m with m|m
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp m
    exact List.mem_append.mpr (.inl (List.mem_map_of_mem h))
  have init : inputs.all (fun y => Belt.basis.contains (low8 y)) := by native_decide
  exact List.mem_append.mpr (.inr (List.contains_iff_mem.mp (List.all_eq_true.mp init _ m)))

/-- The circuit is stored newest first, while Belt.executes reads oldest first. -/
private theorem chronological (wf : wellFormed T) (R : List (Belt.Val × Belt.Val))
    (tail : Belt.executes (memory T) R) :
    Belt.executes Belt.basis ((T.map toBelt).reverse ++ R) := by
  induction T generalizing R with
  | nil => exact tail
  | cons g T ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    rw [List.map_cons,List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih w
    have e : low8 (val g) = low8 g.1 ^^^ low8 g.2 := by unfold low8 val; bv_decide
    refine ⟨available l,available r,?_⟩
    change Belt.executes ((low8 g.1 ^^^ low8 g.2) :: memory T) R
    rw [← e]
    exact tail

private def req : Requests :=
  ([5,13,21,29,6,14,22,30].map row).zip ([4,7,6,5,0,3,2,1].map unit)
private def cols := [4,12,20,28,5,13,21,29,6,14,22,30]
private def targetAt (j : Nat) := low8 (QuietTranspose.read j req)

private theorem facts :
    (∀ x ∈ req.map Prod.fst, x ∈ outputs ∧ Triple.quiet x ∧ band x = x ∧ x ≠ 0) ∧
    req.map Prod.snd ⊆ inputs ∧ cols.Nodup ∧ (∀ j ∈ cols, j < 32) ∧
    (∀ j ∈ cols, QuietTranspose.read j req ≠ 0) ∧ Belt.targets ⊆ cols.map targetAt := by
  have h :
      (req.map Prod.fst).all (fun x => outputs.contains x &&
        (Triple.quiet x && (band x == x && x != 0))) &&
      (req.map Prod.snd).all inputs.contains &&
      decide cols.Nodup && cols.all (fun j => decide (j < 32)) &&
      cols.all (fun j => QuietTranspose.read j req != 0) &&
      Belt.targets.all (cols.map targetAt).contains := by native_decide
  simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne,List.all_eq_true,
    List.contains_iff_mem,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩ := h
  exact ⟨a,fun _ m => b _ m,c,d,e,fun _ m => f _ m⟩

/-- The eight outputs on stripes 5 and 6 alone cost at least 22 gates.
    Their transpose has twelve outputs and computes the Belt targets. -/
private theorem highRows (wf : wellFormed F) (s : req.map Prod.fst ⊆ wires F) :
    22 ≤ F.length := by
  obtain ⟨_,m,nd,r,n,cover⟩ := facts
  obtain ⟨T,w,h,k⟩ := transpose wf s m nd r n
  have b : Belt.executes (memory T) [] := by
    intro x hx
    obtain ⟨j,u,rfl⟩ := List.mem_map.mp (cover hx)
    exact available (h j u)
  have a := Belt.optimum18.2.2 _ (chronological w [] b)
  rw [List.append_nil,List.length_reverse,List.length_map] at a
  rw [show cols.length = 12 from rfl,show req.length = 8 from rfl] at k
  omega

/-- With no cancellation into the quiet high stripes, project to stripes
    4, 5 and 6 and retain only quiet gates with nonzero projections. -/
theorem highCore (keep : Mask → Bool) (p : Routes.Valid F)
    (sub : ∀ x, keep x → Triple.quiet x)
    (witness : ∀ x ∈ ([5,13,21,29,6,14,22,30].map row), keep x)
    (none : ∀ g ∈ F, val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 →
      keep (val g) → keep g.1 ∧ keep g.2) :
    22 ≤ (F.filter (fun g => Triple.quiet (val g) &&
      (val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0))).length := by
  obtain ⟨Q,w,n,h⟩ := reduceBand keep p.ok.1 none
  refine Nat.le_trans (highRows w ?_) (Nat.le_trans n ?_)
  · intro x m
    obtain ⟨o,_,e,d⟩ := facts.1 x m
    have nz : band x ≠ 0 := by rwa [e]
    have a := h _ (p.ok.2 _ o) (witness _ m) nz
    rwa [e] at a
  have cnt (L : List Gate) : (L.filter (counted keep)).length ≤
      (L.filter (counted Triple.quiet)).length := by
    induction L with
    | nil => simp
    | cons g L ih =>
      have t : counted keep g → counted Triple.quiet g := fun m =>
        Bool.and_eq_true_iff.mpr ⟨sub _ (Bool.and_eq_true_iff.mp m).1,(Bool.and_eq_true_iff.mp m).2⟩
      simp only [List.filter_cons]
      grind only [List.length_cons]
  exact cnt F

/-- With no cancellation into the quiet high stripes, project to stripes
    4, 5 and 6 and retain only quiet gates with nonzero projections. -/
theorem highAlone (p : Routes.Valid F)
    (none : ∀ g ∈ F, val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 →
      Triple.quiet (val g) → Triple.quiet g.1 ∧ Triple.quiet g.2) :
    22 ≤ (F.filter (fun g => Triple.quiet (val g) &&
      (val g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0))).length := by
  obtain ⟨Q,w,n,h⟩ := reduceBand Triple.quiet p.ok.1 none
  refine Nat.le_trans (highRows w ?_) n
  intro x m
  obtain ⟨o,q,e,d⟩ := facts.1 x m
  have nz : band x ≠ 0 := by rwa [e]
  have a := h _ (p.ok.2 _ o) q nz
  rwa [e] at a

end MC.Cut.Strip.Fold.Triad.QuietRoutes
