import Complete94

namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {i : Nat} {x : Mask}

/-- One summand has zero projection on stripe i, but the result has
nonzero projection there and lies outside the initial pure stage. -/
def joining (F : List Gate) (i : Nat) (g : Gate) : Bool :=
  decide ((g.1 &&& stripe i = 0 ∨ g.2 &&& stripe i = 0) ∧
    val g &&& stripe i ≠ 0 ∧ val g ∉ stage F)

def outside (i : Nat) (x : Mask) : Mask := x &&& ~~~(stripe i)

private def generators (F : List Gate) (i : Nat) : List Mask :=
  (F.filter (joining F i)).map (fun g => outside i (val g))

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem pure_outside (p : Valid F) (s : i ∈ positions)
    (m : x ∈ stage F) (nz : x &&& stripe i ≠ 0) :
    outside i x ∈ Innovations.sums (generators F i) := by
  have hn : nib i x ≠ 0 := by
    intro h
    exact nz (by simpa using MC.Cut.extract i s x 0 (h.trans (nib0 i).symm))
  have h : x &&& stripe i = x := (stageInfo p.fr).2.2.1 x m i s hn
  rw [show outside i x = 0 by unfold outside; bv_decide]
  exact Innovations.zero _

/-- For a wire meeting the stripe, its complementary projection belongs to
the span of the joining gates. Both nonzero summands can propagate this
property even when their supports overlap. -/
private theorem propagation (p : Valid F) (s : i ∈ positions) (m : x ∈ wires F) :
    x &&& stripe i ≠ 0 → outside i x ∈ Innovations.sums (generators F i) := by
  apply ancestors (P := fun y =>
    y &&& stripe i ≠ 0 → outside i y ∈ Innovations.sums (generators F i)) p.ok.1 _ _ m
  · intro y my _
    exact pure_outside p s ((stageInfo p.fr).1 my)
  · intro g mg left right nz
    by_cases st : val g ∈ stage F
    · exact pure_outside p s st nz
    by_cases z : g.1 &&& stripe i = 0 ∨ g.2 &&& stripe i = 0
    · have w : g ∈ F.filter (joining F i) :=
        List.mem_filter.mpr ⟨mg,decide_eq_true ⟨z,nz,st⟩⟩
      exact generator (List.mem_map.mpr ⟨g,w,rfl⟩)
    have a := left (fun h => z (.inl h))
    have b := right (fun h => z (.inr h))
    rw [show outside i (val g) = outside i g.1 ^^^ outside i g.2 by
      unfold outside val; bv_decide]
    exact Innovations.add a b

private def selected (i : Nat) : List Mask :=
  (primary (col i)).take 3 ++ primary (col ((i+1)%8))

/-- Three outputs in the current column and four in the next have
independent projections off stripe i, for each of the eight choices of i. -/
private theorem certificate : ∀ i ∈ positions, (selected i).length = 7 ∧
    (selected i).all (fun x => x &&& stripe i != 0) = true ∧
    (Innovations.sums ((selected i).map (outside i))).Nodup := by
  native_decide

/-- The complementary projection of any collection of outputs meeting the
stripe yields a rank lower bound on the joining gates for this stripe. -/
theorem rank_bound (p : Valid F) (s : i ∈ positions) {L : List Mask} (out : L ⊆ outputs)
    (nz : L.all (fun x => x &&& stripe i != 0) = true)
    (nd : (Innovations.sums (L.map (outside i))).Nodup) :
    L.length ≤ (F.filter (joining F i)).length := by
  have incl : Innovations.sums (L.map (outside i)) ⊆
      Innovations.sums (generators F i) := by
    apply Innovations.included
    intro y hy
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hy
    exact propagation p s (p.ok.2 _ (out m)) (bne_iff_ne.mp (List.all_eq_true.mp nz x m))
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map,
    generators, List.length_map] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem seven (p : Valid F) (s : i ∈ positions) :
    7 ≤ (F.filter (joining F i)).length := by
  obtain ⟨len,nz,nd⟩ := certificate i s
  rw [← len]
  apply rank_bound p s _ nz nd
  intro x m
  rcases List.mem_append.mp m with first | second
  · exact RankEdit.over i s (List.mem_of_mem_take first)
  · exact RankEdit.over _ (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 8))) second


variable {u : Nib} {L : List Mask}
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

private def targets19 : List Mask :=
  [4,3,1,0].flatMap (fun i => primary (col i)) ++ (primary (col 7)).take 3

private theorem certificate19 :
    targets19.length = 19 ∧
    targets19.all (fun x => x &&& stripe 7 != 0) = true ∧
    triangular (targets19.map (outside 7)) = true := by
  native_decide

/-- Stripe 7 is also used at positions 1, 3 and 4, in addition to 0 and 7. -/
theorem nineteen (p : Valid F) : 19 ≤ (F.filter (joining F 7)).length := by
  obtain ⟨len,nz,t⟩ := certificate19
  rw [← len]
  apply rank_bound p (by decide : 7 ∈ positions) _ nz (independent t)
  intro x m
  rcases List.mem_append.mp m with first | second
  · obtain ⟨j,mj,k⟩ := List.mem_flatMap.mp first
    exact RankEdit.over j ((by decide : [4,3,1,0] ⊆ positions) mj) k
  · exact RankEdit.over 7 (by decide) (List.mem_of_mem_take second)

end MC.Cut.Strip.Fold.Triad.Physical

