import LastPair

namespace MC.Cut.Strip.Fold.Triad.Trio
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask}

def mask : Mask := stripe 2 ||| stripe 3 ||| stripe 4

def both (g : Gate) : Bool :=
  decide (g.1 &&& mask ≠ 0) && decide (g.2 &&& mask ≠ 0) && decide (val g &&& mask ≠ 0)

private def joining (g : Gate) : Bool :=
  decide ((g.1 &&& mask = 0 ∨ g.2 &&& mask = 0) ∧ val g &&& mask ≠ 0)

def outside (x : Mask) : Mask := x &&& ~~~(mask)

private def generators (F : List Gate) : List Mask :=
  (F.filter joining).map (fun g => outside (val g))

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem inputPure :
    ∀ y ∈ inputs, y &&& mask = 0 ∨ outside y = 0 := by
  have h : inputs.all (fun y => decide (y &&& mask = 0 ∨ outside y = 0)) := by native_decide
  exact fun y my => of_decide_eq_true (List.all_eq_true.mp h y my)

/-- For a wire meeting the mask, its complementary projection belongs to
the span of the joining gates. Both nonzero summands can propagate this
property even when their supports overlap. -/
private theorem propagation (p : Valid F) (m : x ∈ wires F) :
    x &&& mask ≠ 0 → outside x ∈ Innovations.sums (generators F) := by
  apply ancestors (P := fun y =>
    y &&& mask ≠ 0 → outside y ∈ Innovations.sums (generators F)) p.ok.1 _ _ m
  · intro y my _
    intro nz
    rw [(inputPure y my).resolve_left nz]
    exact Innovations.zero _
  · intro g mg left right nz
    by_cases z : g.1 &&& mask = 0 ∨ g.2 &&& mask = 0
    · have w : g ∈ F.filter joining :=
        List.mem_filter.mpr ⟨mg,decide_eq_true ⟨z,nz⟩⟩
      exact generator (List.mem_map.mpr ⟨g,w,rfl⟩)
    have a := left (fun h => z (.inl h))
    have b := right (fun h => z (.inr h))
    rw [show outside (val g) = outside g.1 ^^^ outside g.2 by
      unfold outside val; bv_decide]
    exact Innovations.add a b

variable {i : Nat} {u : Nib} {L : List Mask}
private def trace4 (m v : Nib) : Nib :=
  let a := m &&& v
  (a ^^^ (a >>> 1) ^^^ (a >>> 2) ^^^ (a >>> 3)) &&& 1

private def probe (i : Nat) (u : Nib) (x : Mask) := trace4 u (nib i x)

private theorem probeXor (i : Nat) (u : Nib) (x y : Mask) :
    probe i u (x ^^^ y) = probe i u x ^^^ probe i u y := by
  unfold probe
  rw [nibXor]
  unfold trace4
  unfold Nib at *
  bv_decide

private theorem probeSums (hz : ∀ y ∈ L, probe i u y = 0)
    (m : x ∈ Innovations.sums L) : probe i u x = 0 := by
  induction L generalizing x with
  | nil =>
    simp [Innovations.sums] at m
    rw [m,probe,nib0]
    unfold trace4
    bv_decide
  | cons a as ih =>
    have htail : ∀ y ∈ as, probe i u y = 0 := fun y my => hz y (List.mem_cons_of_mem _ my)
    rcases List.mem_append.mp m with l | r
    · exact ih htail l
    · obtain ⟨b,k,rfl⟩ := List.mem_map.mp r
      have hb : probe i u b = 0 := ih htail k
      rw [probeXor,hz a (by simp),hb]
      rfl

private def probes : List (Nat × Nib) :=
  positions.flatMap (fun j => (List.range 16).map (fun n => (j,BitVec.ofNat 4 n)))

/-- A nonzero linear functional for each row that vanishes on every later row. -/
private def triangular : List Mask → Bool
  | [] => true
  | x :: xs => probes.any (fun d =>
      probe d.1 d.2 x != 0 && xs.all (fun y => probe d.1 d.2 y == 0)) && triangular xs

private theorem independent (t : triangular L = true) : (Innovations.sums L).Nodup := by
  induction L with
  | nil => simp [Innovations.sums]
  | cons a as ih =>
    simp only [triangular,Bool.and_eq_true,List.any_eq_true,List.all_eq_true,
      beq_iff_eq,bne_iff_ne] at t
    obtain ⟨⟨d,_,nz,hz⟩,ht⟩ := t
    have nd := ih ht
    apply List.nodup_append.mpr
    refine ⟨nd,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h ((BitVec.xor_right_inj a).mp e)) nd
    · intro x mx y my eq
      obtain ⟨b,mb,rfl⟩ := List.mem_map.mp my
      have k := probeSums hz mx
      rw [eq,probeXor,probeSums hz mb] at k
      exact nz (by bv_decide)



private def selected : List Mask :=
  primary (col 5) ++ (primary (col 3)).take 3 ++ (primary (col 2)).take 3

private theorem certificate :
    selected.length = 10 ∧ selected ⊆ outputs ∧
    selected.all (fun x => x &&& mask != 0) = true ∧
    triangular (selected.map outside) = true := by native_decide

theorem joins (p : Valid F) : 10 ≤ (F.filter joining).length := by
  obtain ⟨len,out,nz,t⟩ := certificate
  have nd := independent t
  have incl : Innovations.sums (selected.map outside) ⊆ Innovations.sums (generators F) := by
    apply Innovations.included
    intro y hy
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hy
    exact propagation p (p.ok.2 _ (out m)) (bne_iff_ne.mp (List.all_eq_true.mp nz x m))
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map, len,
    generators, List.length_map] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

private theorem splitCount (F : List Gate) :
    (F.filter joining).length + (F.filter both).length ≤
    (F.filter (fun g => val g &&& mask != 0)).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    have a : joining g = true ↔ (g.1 &&& mask = 0 ∨ g.2 &&& mask = 0) ∧ val g &&& mask ≠ 0 := by
      simp only [joining,decide_eq_true_eq]
    have b : both g = true ↔ (g.1 &&& mask ≠ 0 ∧ g.2 &&& mask ≠ 0) ∧ val g &&& mask ≠ 0 := by
      simp only [both,Bool.and_eq_true,decide_eq_true_eq]
    simp only [bne_iff_ne]
    split <;> split <;> split <;> simp only [List.length_cons] at * <;> first | omega | grind

theorem ten (p : Valid F) : 10 + (F.filter both).length ≤
    (F.filter (fun g => val g &&& mask != 0)).length := by
  have := joins p
  have := splitCount F
  omega

end MC.Cut.Strip.Fold.Triad.Trio
