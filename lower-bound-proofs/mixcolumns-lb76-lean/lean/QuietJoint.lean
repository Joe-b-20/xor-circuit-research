import QuietProjection
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
namespace Quotient

/-- Eleven independent quiet targets, omitting any one fifth row. -/
def targets (d : Mask) := localRows.erase d
def matching (d : Mask) (B : Word) (x : Mask) :=
  let P := sums (targets d)
  (((0 :: d :: inputs) ++ B).filter (fun z => P.contains (x ^^^ z))).headD 0

def normalized (d : Mask) (B : Word) (x : Mask) := x ^^^ matching d B x
def Separated (d : Mask) (B : Word) :=
  ∀ x ∈ (0 :: d :: inputs) ++ B, matching d B x = x

variable {d : Mask} {B : Word}

private theorem base : leftRows.all (fun d =>
    ((0 :: d :: inputs).all (fun x => matching d [] x == x)) &&
    decide (targets d ⊆ outputs) &&
    decide ((sums (targets d)).Nodup) &&
    decide ((targets d).length = 11)) := by native_decide

theorem initial (hd : d ∈ leftRows) : Separated d [] := by
  intro x m
  exact beq_iff_eq.mp (List.all_eq_true.mp
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (List.all_eq_true.mp base d hd)).1).1).1 x
    (by simpa using m))

private theorem adjustEq (B : Word) (m : x ^^^ y ∈ sums (targets d)) :
    matching d B x = matching d B y := by
  have a (a b : Mask) (h : a ^^^ b ∈ sums (targets d)) (z : Mask)
      (k : a ^^^ z ∈ sums (targets d)) : b ^^^ z ∈ sums (targets d) := by
    rw [show b ^^^ z = (a ^^^ b) ^^^ (a ^^^ z) by bv_decide]
    exact Innovations.add h k
  unfold matching
  dsimp only
  congr 1
  apply List.filter_congr
  intro z _
  apply Bool.eq_iff_iff.mpr
  simp only [List.contains_iff_mem]
  exact ⟨a _ _ m _,a _ _ (by rw [BitVec.xor_comm];exact m) _⟩

private theorem zeroNorm (s : Separated d B) (m : x ∈ (0 :: d :: inputs) ++ B) :
    normalized d B x = 0 := by
  rw [normalized,s x m]; bv_decide

private theorem eqNorm (s : Separated d B) (m : x ∈ targets d) :
    normalized d B x = x := by
  have h : x ^^^ 0 ∈ sums (targets d) := by rw [show x ^^^ 0 = x by bv_decide];exact gen m
  have z := s 0 (List.mem_append_left _ List.mem_cons_self)
  rw [normalized,adjustEq _ h,z]; bv_decide

private theorem addNorm (B : Word) (m : x ^^^ y ∈ targets d) :
    x ^^^ y = normalized d B x ^^^ normalized d B y := by
  rw [normalized,normalized,adjustEq B (gen m)];bv_decide

/-- A row can be paid as an exit only when its actual gate has
at least one nonquiet operand. -/
def waived (F : List Gate) (x : Mask) :=
  F.any fun g => val g == x && (!Triple.quiet g.1 || !Triple.quiet g.2)

/-- Only immediate helper parents of non-exiting quiet targets count.
The list B can reserve one helper in each class modulo the target span
which does not already contain a free signal. -/
def adj (F : List Gate) (d : Mask) (B : Word) (g : Gate) :=
  aux g && !B.contains (val g) &&
    F.any (fun u => (targets d).contains (val u) &&
      !waived F (val u) &&
      (u.1 == val g || u.2 == val g))

def exceptions (F : List Gate) (d : Mask) := (targets d).filter (waived F)

theorem exitCharge (ok : Computes F) (d : Mask) :
    (exceptions F d).length ≤ (Exterior.captured F localRows).length := by
  have a : exceptions F d ⊆ Exterior.captured F localRows := by
    intro t u
    obtain ⟨v,w⟩ := List.mem_filter.mp u
    obtain ⟨g,k,q⟩ := List.any_eq_true.mp w
    obtain ⟨e,h⟩ := Bool.and_eq_true_iff.mp q
    have z := Exterior.touch ok k (by simpa using h)
    rw [beq_iff_eq.mp e] at z
    exact List.mem_filter.mpr ⟨List.erase_subset v,List.contains_iff_mem.mpr z⟩
  have nd : (exceptions F d).Nodup := List.filter_sublist.nodup ((show localRows.Nodup by native_decide).erase d)
  exact subLen nd (fun _ m => a m)


def roots (F : List Gate) (d : Mask) (B : Word) :=
  exceptions F d ++ (F.filter (adj F d B)).map (fun g => normalized d B (val g))

private theorem coverAll (p : Valid F) (s : Separated d B) (m : x ∈ targets d) :
    x ∈ sums (roots F d B) := by
  have k : x ∈ wires F := p.ok.2 _ ((show localRows ⊆ outputs by native_decide) (List.erase_subset m))
  apply ancestors (P := fun z => z ∈ targets d → z ∈ sums (roots F d B)) p.ok.1 _ _ k m
  · intro z u _ v
    have a := List.all_eq_true.mp (show inputs.all (fun z => !localRows.contains z) by native_decide) z u
    have t : z ∈ localRows := List.erase_subset v
    simp [t] at a
  intro u w a b t
  by_cases paid : waived F (val u)
  · exact gen (List.mem_append_left _ (List.mem_filter.mpr ⟨t,paid⟩))
  have qp : Triple.quiet u.1 ∧ Triple.quiet u.2 := by
    apply Classical.byContradiction; intro no
    exact paid (List.any_eq_true.mpr ⟨u,w,by simp;grind⟩)
  obtain ⟨l,j⟩ := Flow.parents p w
  have one (y : Mask) (z : y ∈ wires F) (q : Triple.quiet y)
      (h : y ∈ targets d → y ∈ sums (roots F d B))
      (e : u.1 = y ∨ u.2 = y) : normalized d B y ∈ sums (roots F d B) := by
    by_cases eq : y ∈ (0 :: d :: inputs) ++ B
    · rw [zeroNorm s eq];exact Innovations.zero _
    have n : y ≠ d ∧ y ∉ inputs ∧ y ∉ B := by simp at eq;grind
    by_cases row : y ∈ localRows
    · have v : y ∈ targets d := (List.mem_erase_of_ne n.1).mpr row
      rw [eqNorm s v];exact h v
    rcases List.mem_append.mp z with m|m
    · obtain ⟨g,k,rfl⟩ := List.mem_map.mp m
      have pay : adj F d B g := by
        simp only [adj,aux,Bool.and_eq_true,Bool.not_eq_true',List.any_eq_true,
          List.contains_iff_mem,Bool.or_eq_true,beq_iff_eq]
        exact ⟨⟨⟨q,by simpa using row⟩,by simpa using n.2.2⟩,u,w,⟨t,by simpa using paid⟩,e⟩
      apply gen
      exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,pay⟩))
    exact (n.2.1 m).elim
  rw [val,addNorm B t]
  exact Innovations.add (one _ l qp.1 a (.inl rfl)) (one _ j qp.2 b (.inr rfl))

/-- Unrestricted joint rank bound. The three groups may share any
number of mixed parents and any previous output may be reused. -/
theorem eleven (p : Valid F) (hd : d ∈ leftRows) (s : Separated d B) :
    11 ≤ (exceptions F d).length + (F.filter (adj F d B)).length := by
  have a := Innovations.included (L:=targets d) (fun _ h => coverAll p s h)
  have tab := Bool.and_eq_true_iff.mp (List.all_eq_true.mp base d hd)
  have nd := of_decide_eq_true (Bool.and_eq_true_iff.mp tab.1).2
  have k := MC.Sharing.length_le nd (fun _ x => a x)
  rw [Innovations.sumsize,Innovations.sumsize] at k
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k
  rw [of_decide_eq_true tab.2,roots,List.length_append,List.length_map] at b
  exact b

/-- Quiet nonoutput gates which the direct-parent bound did not need.
This includes every reserved representative. -/
def remaining (F : List Gate) (d : Mask) (B : Word) (g : Gate) :=
  aux g && !adj F d B g

private theorem partition (F G : List Gate) (d : Mask) (B : Word) :
    (G.filter aux).length =
    (G.filter (adj F d B)).length + (G.filter (remaining F d B)).length := by
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : adj F d B g → aux g := fun u => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp u).1).1
    simp only [List.filter_cons,remaining,Bool.and_eq_true,Bool.not_eq_true']
    grind only [List.length_cons]

theorem physical (p : Valid F) (hd : d ∈ leftRows) (s : Separated d B) :
    23 + Exterior.visible F + (F.filter (remaining F d B)).length ≤
      F.length + (exceptions F d).length := by
  have a := eleven p hd s
  have b := total p
  rw [partition F F d B] at b
  omega

theorem physicalBase (p : Valid F) (hd : d ∈ leftRows) :
    23 + Exterior.visible F + (F.filter (remaining F d [])).length ≤
      F.length + (exceptions F d).length := physical p hd (initial hd)

/-- Physical charge, also for an unrestricted submitted circuit at
the current lower endpoint. -/
theorem endpoint (ok : Computes F) (l : F.length ≤ 76) (hd : d ∈ leftRows) (s : Separated d B) :
    Exterior.over F + Exterior.cost (Exterior.captured F localRows).length +
      (F.filter (remaining F d B)).length ≤ 7 + (exceptions F d).length := by
  have p := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have := physical p hd s
  have := (Exterior.overPrice46 ok).1
  omega

theorem noCapture (ok : Computes F) (l : F.length ≤ 76) (hd : d ∈ leftRows) (s : Separated d B)
    (h : (F.filter Seventh.incoming).length ≤ 14) :
    Exterior.over F + (F.filter (remaining F d B)).length ≤ 7 := by
  have a := endpoint ok l hd s
  have t := (Exterior.table ok).1
  have z : (Exterior.captured F localRows).length = 0 := by
    unfold Exterior.cost at t
    repeat' first | omega | split at t
  have b := exitCharge ok d
  omega

theorem throughSeven (ok : Computes F) (hd : d ∈ leftRows) (s : Separated d B)
    (h : (F.filter Seventh.incoming).length ≤ 14)
    (k : 8 ≤ Exterior.over F + (F.filter (remaining F d B)).length) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt; intro l
  have := noCapture ok (by omega) hd s h
  omega
/-- A small number of actual exits is compensated by the rank
payment, irrespective of the number of incoming wires or captured rows. -/
theorem smallExits (ok : Computes F) (l : F.length ≤ 76) (hd : d ∈ leftRows)
    (s : Separated d B) (h : (exceptions F d).length ≤ 1 ∨
      ((exceptions F d).length ≤ 3 ∧ ∀ x ∈ lowRows, ¬waived F x)) :
    Exterior.over F + (F.filter (remaining F d B)).length ≤ 7 := by
  have p := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have y := physical p hd s
  rcases h with h|⟨h,t⟩
  · have u := endpoint ok l hd s
    have b := exitCharge ok d
    unfold Exterior.cost at u
    repeat' first | omega | split at u
  have a : exceptions F d ⊆ Exterior.captured F shortRows := by
    intro x u
    obtain ⟨v,w⟩ := List.mem_filter.mp u
    have m : x ∈ localRows := List.erase_subset v
    rw [show localRows = lowRows ++ shortRows from List.append_assoc ..] at m
    have b := (List.mem_append.mp m).resolve_left (fun c => t x c w)
    obtain ⟨g,k,q⟩ := List.any_eq_true.mp w
    obtain ⟨e,j⟩ := Bool.and_eq_true_iff.mp q
    have z := Exterior.touch ok k (by simpa using j)
    rw [beq_iff_eq.mp e] at z
    exact List.mem_filter.mpr ⟨b,List.contains_iff_mem.mpr z⟩
  have nd : (exceptions F d).Nodup :=
    List.filter_sublist.nodup ((show localRows.Nodup by native_decide).erase d)
  have uy := subLen nd (fun _ m => a m)
  have v := (Exterior.overPrice46 ok).2
  unfold shortCost at v
  repeat' first | omega | split at v

theorem actual77 (ok : Computes F) (hd : d ∈ leftRows) (s : Separated d B)
    (h : (exceptions F d).length ≤ 1 ∨
      ((exceptions F d).length ≤ 3 ∧ ∀ x ∈ lowRows, ¬waived F x))
    (k : 8 ≤ Exterior.over F + (F.filter (remaining F d B)).length) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt; intro l
  have := smallExits ok (by omega) hd s h
  omega

end Quotient
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
