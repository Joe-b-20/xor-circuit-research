import QuietDouble
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Classical
open MC.Innovations (sums)
open Triple (quiet)
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x : Mask} {g : Gate}
namespace UpperInputs

def part (x : Mask) := x &&& (stripe 4 ||| stripe 5 ||| stripe 6)
def hit (g : Gate) := Seventh.incoming g && (part (Exterior.edge g) != 0)
def basis (F : List Gate) := (F.filter hit).map (fun g => part (Exterior.edge g))

private theorem split (x y : Mask) : part (x ^^^ y) = part x ^^^ part y := by
  unfold part;bv_decide

private theorem label (m : g ∈ F) (u : Seventh.incoming g) :
    part (Exterior.edge g) ∈ sums (basis F) := by
  by_cases h : part (Exterior.edge g) = 0
  · rw [h];exact Innovations.zero _
  have e : part (Exterior.edge g) ∈ basis F := List.mem_map_of_mem (f:=fun g => part (Exterior.edge g))
    (List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨u,bne_iff_ne.mpr h⟩⟩)
  generalize basis F = W at *
  induction W with
  | nil => contradiction
  | cons a W ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp e with l|r
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero _,by simp [l]⟩)
    exact .inl (ih r)

theorem span (p : Valid F) (m : x ∈ wires F) (q : ¬quiet x) :
    part x ∈ sums (basis F) := by
  revert q
  apply ancestors (P:=fun y => ¬quiet y → part y ∈ sums (basis F)) p.ok.1 _ _ m
  · intro y my _ nq
    have init : inputs.all (fun z => quiet z || part z == 0) := by native_decide
    have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp init _ my)).resolve_left nq
    rw [beq_iff_eq.mp h]
    exact Innovations.zero _
  intro g mg a b nq
  have one : quiet g.1 → ¬quiet g.2 := by
    intro u v;apply nq
    simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
      bne_eq_false_iff_eq,beq_iff_eq] at u v ⊢
    unfold val;bv_decide
  rw [val,split]
  by_cases l : quiet g.1 = true
  · have w := label mg (by simp [Seventh.incoming,nq,l])
    rw [Exterior.edge,if_pos l] at w
    exact Innovations.add w (b (one l))
  by_cases r : quiet g.2 = true
  · have w := label mg (by simp [Seventh.incoming,nq,r])
    rw [Exterior.edge,if_neg l] at w
    exact Innovations.add (a l) w
  exact Innovations.add (a l) (b r)

def sevenRows := primary (col 4) ++ (primary (col 7)).take 3

theorem rank {U : Word} (d : (sums (U.map part)).Nodup)
    (h : ∀ x ∈ U, part x ∈ sums (basis F)) :
    U.length ≤ (F.filter hit).length := by
  have inc := Innovations.included (L:=U.map part) (T:=basis F) (by
    intro x m;obtain ⟨y,u,rfl⟩ := List.mem_map.mp m;exact h y u)
  have v := MC.Sharing.length_le d (fun _ m => inc m)
  rw [Innovations.sumsize,Innovations.sumsize,List.length_map,basis,List.length_map] at v
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp v

theorem required (p : Valid F) (m : x ∈ sevenRows) :
    part x ∈ sums (basis F) := by
  have t : sevenRows ⊆ outputs ∧ sevenRows.all (fun y => !quiet y) := by native_decide
  exact span p (p.ok.2 x (t.1 m)) (by simpa using List.all_eq_true.mp t.2 x m)

theorem extra (p : Valid F) (h : Pay F 5) :
    8 ≤ (F.filter hit).length := by
  obtain ⟨g,m,u,a⟩ := h
  have t : (primary (col 5)).all (fun z => quiet z && decide (sums ((z::sevenRows).map part)).Nodup) := by
    native_decide
  obtain ⟨q,d₀⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp t _ u)
  have d := of_decide_eq_true d₀
  have both : ¬quiet g.1 ∧ ¬quiet g.2 := by
    clear d d₀ t u m p
    have same (y z : Mask) (v : quiet (y ^^^ z)) (u : quiet y) : quiet z := by
      simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
        bne_eq_false_iff_eq,beq_iff_eq] at u v ⊢
      bv_decide
    have e : quiet (g.2 ^^^ g.1) := by rw [BitVec.xor_comm];exact q
    exact ⟨fun u => (a.resolve_left (not_not.mpr u)) (same _ _ q u),
      fun u => (a.resolve_right (not_not.mpr u)) (same _ _ e u)⟩
  refine rank (U:=val g::sevenRows) (F:=F) d ?_
  intro x v
  rcases List.mem_cons.mp v with rfl|v
  · obtain ⟨l,r⟩ := Flow.parents p m
    rw [val,split]
    exact Innovations.add (span p l both.1) (span p r both.2)
  exact required p v
end UpperInputs

/-- The seven independent high directions, plus one when a fifth
    output is computed by visible cancellation, require distinct entries. -/
theorem highCost (p : Routes.Valid F) :
    7 + (if Pay F 5 then 1 else 0) ≤ (F.filter (fun g => Seventh.incoming g &&
      (Exterior.edge g &&& (stripe 4 ||| stripe 5 ||| stripe 6) != 0))).length := by
  split
  next a => exact UpperInputs.extra p a
  exact UpperInputs.rank (U:=UpperInputs.sevenRows) (F:=F) (by native_decide)
    (fun _ m => UpperInputs.required p m)

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
