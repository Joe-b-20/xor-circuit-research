import MultiExtra

namespace MC.Cut.Strip.Fold.Triad.Multi
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {i : Nat}
private def rankGenerators (F : List Gate) (i : Nat) : List Mask :=
  (F.filter (joining F i)).map (fun g => outside i (val g))

private theorem rankGenerator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem rankPure (p : Valid F) (hi : i ∈ positions)
    (m : x ∈ stage F) (nz : x &&& belt i ≠ 0) :
    outside i x ∈ Innovations.sums (rankGenerators F i) := by
  have localize (j : Nat) (s : j ∈ positions) (n : x &&& stripe j ≠ 0) : x &&& stripe j = x := by
    have h : nib j x ≠ 0 := by
      intro z
      exact n (by simpa using MC.Cut.extract j s x 0 (z.trans (nib0 j).symm))
    exact (stageInfo p.fr).2.2.1 x m j s h
  unfold belt at nz
  have e : outside i x = 0 := by
    unfold outside belt
    by_cases z : x &&& stripe i = 0
    · have n : x &&& stripe ((i+1)%8) ≠ 0 := by bv_decide
      have h := localize _ (List.mem_range.mpr (Nat.mod_lt _ (by decide : 0 < 8))) n
      bv_decide
    · have h := localize i hi z
      bv_decide
  rw [e]
  exact Innovations.zero _

/-- For a wire meeting the belt, its complementary projection belongs to
the span of the joining gates. Both nonzero summands can propagate this
property even when their supports overlap. -/
private theorem rankPropagation (p : Valid F) (hi : i ∈ positions) (m : x ∈ wires F) :
    x &&& belt i ≠ 0 → outside i x ∈ Innovations.sums (rankGenerators F i) := by
  apply ancestors (P := fun y =>
    y &&& belt i ≠ 0 → outside i y ∈ Innovations.sums (rankGenerators F i)) p.ok.1 _ _ m
  · intro y my _
    exact rankPure p hi ((stageInfo p.fr).1 my)
  · intro g mg left right nz
    by_cases st : val g ∈ stage F
    · exact rankPure p hi st nz
    by_cases z : g.1 &&& belt i = 0 ∨ g.2 &&& belt i = 0
    · have w : g ∈ F.filter (joining F i) :=
        List.mem_filter.mpr ⟨mg,decide_eq_true ⟨z,nz,st⟩⟩
      exact rankGenerator (List.mem_map.mpr ⟨g,w,rfl⟩)
    have a := left (fun h => z (.inl h))
    have b := right (fun h => z (.inr h))
    rw [show outside i (val g) = outside i g.1 ^^^ outside i g.2 by
      unfold outside val; bv_decide]
    exact Innovations.add a b

open Innovations (sums)
variable {φ : Mask → Mask} {W L : Word}

/-- All translates of L by members of W. -/
private def shifts : Word → Word → Word
  | [], _ => []
  | x :: xs, L => L.map (x ^^^ ·) ++ shifts xs L

private theorem sizeShifts (W L : Word) : (shifts W L).length = W.length * L.length := by
  induction W with
  | nil => simp [shifts]
  | cons x xs ih => simp [shifts,ih,Nat.add_mul,Nat.add_comm]

private theorem shiftsMem (m : x ∈ shifts W L) :
    ∃ a ∈ W, ∃ b ∈ L, a ^^^ b = x := by
  induction W with
  | nil => simp [shifts] at m
  | cons a xs ih =>
    rcases List.mem_append.mp m with y | z
    · exact ⟨a,List.mem_cons_self,List.mem_map.mp y⟩
    obtain ⟨c,h,d,k,t⟩ := ih z
    exact ⟨c,List.mem_cons_of_mem _ h,d,k,t⟩

private theorem distinctShifts (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y)
    (nd : L.Nodup) (zero : ∀ x ∈ L, φ x = 0) (ind : (W.map φ).Nodup) :
    (shifts W L).Nodup := by
  induction W with
  | nil => simp [shifts]
  | cons a xs ih =>
    obtain ⟨miss,rest⟩ := List.nodup_cons.mp ind
    apply List.nodup_append.mpr
    refine ⟨?_,ih rest,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun h e => h ((BitVec.xor_right_inj a).mp e)) nd
    intro x mx y my eq
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mx
    obtain ⟨c,hc,d,hd,rfl⟩ := shiftsMem my
    have h := congrArg φ eq
    rw [lin,lin,zero b hb,zero d hd] at h
    exact miss (List.mem_map.mpr ⟨c,hc,by bv_decide⟩)

private theorem zeroSums (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y)
    (z : ∀ x ∈ L, φ x = 0) (m : x ∈ sums L) : φ x = 0 := by
  induction L generalizing x with
  | nil =>
    simp [Innovations.sums] at m
    rw [m]
    have a := lin 0 0
    rw [show (0 : Mask) ^^^ 0 = 0 by rfl] at a
    bv_decide
  | cons y ys ih =>
    have t : ∀ a ∈ ys, φ a = 0 := fun a ma => z a (List.mem_cons_of_mem _ ma)
    rcases List.mem_append.mp m with l | r
    · exact ih t l
    obtain ⟨b,hb,rfl⟩ := List.mem_map.mp r
    rw [lin,z _ List.mem_cons_self,ih t hb]
    rfl

private theorem mapSums (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y) (L : Word) :
    (sums L).map φ = sums (L.map φ) := by
  induction L with
  | nil =>
    have a : φ 0 = 0 := zeroSums (L:=[]) lin (by simp) (Innovations.zero _)
    simp only [Innovations.sums,List.map_nil,List.map_cons,a]
  | cons y ys ih =>
    simp only [Innovations.sums,List.map_append,List.map_map,List.map_cons]
    rw [← ih,List.map_map]
    simp only [Function.comp_def,lin]

/-- Distinct values of a linear map vanishing on the external outputs
are distinct cosets of the forced external span. -/
private theorem capacity (p : Valid F) (s : i ∈ positions)
    (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y)
    (off : ∀ y ∈ external i, φ y = 0)
    (sub : W ⊆ sums (rankGenerators F i)) (nd : (W.map φ).Nodup) :
    W.length ≤ 2 ^ ((F.filter (involved i)).length - requirement i) := by
  obtain ⟨L,len,sel,n,_⟩ := rank_exact s
  have inc : sums L ⊆ sums (rankGenerators F i) := by
    apply Innovations.included
    intro y my
    obtain ⟨z,mz,rfl⟩ := List.mem_map.mp (sel my)
    obtain ⟨o,nz⟩ := List.mem_filter.mp mz
    exact rankPropagation p s (p.ok.2 _ o) (bne_iff_ne.mp nz)
  have zero : ∀ x ∈ sums L, φ x = 0 :=
    fun _ m => zeroSums lin (fun _ a => off _ (sel a)) m
  have nds := distinctShifts lin n zero nd
  have a : shifts W (sums L) ⊆ sums (rankGenerators F i) := by
    intro x hx
    obtain ⟨u,mu,v,mv,rfl⟩ := shiftsMem hx
    exact Innovations.add (sub mu) (inc mv)
  have b := subLen nds a
  rw [sizeShifts,Innovations.sumsize,Innovations.sumsize,len,rankGenerators,List.length_map] at b
  have lim := separated F i
  have cost := firstCost p.ok s
  have pow : 0 < 2 ^ rank i := Nat.pow_pos (by decide)
  apply (Nat.mul_le_mul_right_iff pow).mp
  rw [← Nat.pow_add]
  apply Nat.le_trans b
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr
  unfold requirement
  omega

/-- Count distinct linear signatures of the active wires. Zero may be
included in W, for example when a pure input is available. -/
theorem distinct_excess (p : Valid F) (s : i ∈ positions)
    (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y)
    (off : ∀ y ∈ external i, φ y = 0)
    (mem : ∀ x ∈ W, x ∈ wires F ∧ x &&& belt i ≠ 0)
    (nd : (W.map (fun x => φ (outside i x))).Nodup) :
    W.length ≤ 2 ^ ((F.filter (involved i)).length - requirement i) := by
  have sub : W.map (outside i) ⊆ sums (rankGenerators F i) := by
    intro y my
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    exact rankPropagation p s (mem _ mx).1 (mem _ mx).2
  have z := capacity p s lin off sub (by rw [List.map_map];exact nd)
  rwa [List.length_map] at z

/-- Every independent signature outside the forced span costs an extra
gate. The signature may be any linear map vanishing on the projected
outputs of this pair. -/
theorem rank_excess (p : Valid F) (s : i ∈ positions)
    (lin : ∀ x y, φ (x ^^^ y) = φ x ^^^ φ y)
    (off : ∀ y ∈ external i, φ y = 0)
    (mem : ∀ x ∈ W, x ∈ wires F ∧ x &&& belt i ≠ 0)
    (nd : (sums (W.map (fun x => φ (outside i x)))).Nodup) :
    requirement i + W.length ≤ (F.filter (involved i)).length := by
  have sub : sums (W.map (outside i)) ⊆ sums (rankGenerators F i) := by
    apply Innovations.included
    intro y my
    obtain ⟨x,mx,rfl⟩ := List.mem_map.mp my
    exact rankPropagation p s (mem _ mx).1 (mem _ mx).2
  have z := capacity p s lin off sub (by rw [mapSums lin,List.map_map];exact nd)
  rw [Innovations.sumsize,List.length_map,Nat.pow_le_pow_iff_right (by decide : 1 < 2)] at z
  have := adjacent p s
  omega

/-- In particular, choose an arbitrary mask of unused bits disjoint
from the pair, and any list of gates whose projected values are independent. -/
theorem overlap (p : Valid F) (s : i ∈ positions) {M : Mask}
    (apart : belt i &&& M = 0) (unused : ∀ y ∈ external i, y &&& M = 0)
    {G : List Gate} (sub : G ⊆ F.filter (involved i))
    (nd : (sums (G.map (fun g => val g &&& M))).Nodup) :
    requirement i + G.length ≤ (F.filter (involved i)).length := by
  have e (y : Mask) : outside i y &&& M = y &&& M := by unfold outside; bv_decide
  rw [← List.length_map val]
  apply rank_excess (φ:=fun x => x &&& M) p s (by intro x y; bv_decide) unused
  · intro x m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,a⟩ := List.mem_filter.mp (sub mg)
    exact ⟨List.mem_append.mpr (.inl (List.mem_map_of_mem v)),bne_iff_ne.mp a⟩
  · simp only [List.map_map,Function.comp_def,e]
    exact nd

end MC.Cut.Strip.Fold.Triad.Multi
