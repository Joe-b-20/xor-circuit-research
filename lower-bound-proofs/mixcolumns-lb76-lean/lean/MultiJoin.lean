import Complete94

namespace MC.Cut.Strip.Fold.Triad.Multi
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {i : Nat}

def belt (i : Nat) : Mask := stripe i ||| stripe ((i+1)%8)

def joining (F : List Gate) (i : Nat) (g : Gate) : Bool :=
  decide ((g.1 &&& belt i = 0 ∨ g.2 &&& belt i = 0) ∧
    val g &&& belt i ≠ 0 ∧ val g ∉ stage F)

def outside (i : Nat) (x : Mask) : Mask := x &&& ~~~(belt i)

def rank (i : Nat) : Nat :=
  if i = 6 then 19 else if i = 7 then 15 else if i = 2 ∨ i = 3 then 10 else 7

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

private theorem pure_outside (p : Valid F) (hi : i ∈ positions)
    (m : x ∈ stage F) (nz : x &&& belt i ≠ 0) :
    outside i x ∈ Innovations.sums (generators F i) := by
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
private theorem propagation (p : Valid F) (hi : i ∈ positions) (m : x ∈ wires F) :
    x &&& belt i ≠ 0 → outside i x ∈ Innovations.sums (generators F i) := by
  apply ancestors (P := fun y =>
    y &&& belt i ≠ 0 → outside i y ∈ Innovations.sums (generators F i)) p.ok.1 _ _ m
  · intro y my _
    exact pure_outside p hi ((stageInfo p.fr).1 my)
  · intro g mg left right nz
    by_cases st : val g ∈ stage F
    · exact pure_outside p hi st nz
    by_cases z : g.1 &&& belt i = 0 ∨ g.2 &&& belt i = 0
    · have w : g ∈ F.filter (joining F i) :=
        List.mem_filter.mpr ⟨mg,decide_eq_true ⟨z,nz,st⟩⟩
      exact generator (List.mem_map.mpr ⟨g,w,rfl⟩)
    have a := left (fun h => z (.inl h))
    have b := right (fun h => z (.inr h))
    rw [show outside i (val g) = outside i g.1 ^^^ outside i g.2 by
      unfold outside val; bv_decide]
    exact Innovations.add a b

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


/-- An ordered basis drawn directly from the output rows. -/
def selected (i : Nat) : List Mask :=
  if i = 6 then
    [4,3,1,0].flatMap (fun j => primary (col j)) ++ (primary (col 6)).take 3
  else if i = 7 then
    [4,3,1].flatMap (fun j => primary (col j)) ++ (primary (col 7)).take 3
  else
    primary (col (i+2)) ++ (primary (col i)).take 3 ++
      if i = 2 ∨ i = 3 then (primary (col (i+1))).take 3 else []

private theorem certificate : ∀ i ∈ positions,
    (selected i).length = rank i ∧ selected i ⊆ outputs ∧
    (selected i).all (fun x => x &&& belt i != 0) = true ∧
    triangular ((selected i).map (outside i)) = true := by
  native_decide

theorem joins (p : Valid F) (s : i ∈ positions) :
    rank i ≤ (F.filter (joining F i)).length := by
  obtain ⟨len,out,nz,t⟩ := certificate i s
  have nd := independent t
  have incl : Innovations.sums ((selected i).map (outside i)) ⊆
      Innovations.sums (generators F i) := by
    apply Innovations.included
    intro y hy
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hy
    exact propagation p s (p.ok.2 _ (out m)) (bne_iff_ne.mp (List.all_eq_true.mp nz x m))
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map, len,
    generators, List.length_map] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

/-- Projections outside the belt of every output touching the belt. -/
def external (i : Nat) : List Mask :=
  (outputs.filter (fun x => x &&& belt i != 0)).map (outside i)

/-- Zero, basis vectors and triples suffice for these tiny bases. -/
private def small (L : List Mask) (x : Mask) : Bool :=
  x == 0 || L.contains x ||
    L.any (fun a => L.any (fun b => L.any (fun c => (a ^^^ b ^^^ c) == x)))

private theorem covered : ∀ i ∈ positions,
    (external i).all (small ((selected i).map (outside i))) = true := by
  native_decide

private theorem small_mem (h : small L x = true) : x ∈ Innovations.sums L := by
  simp only [small,Bool.or_eq_true,List.any_eq_true,List.contains_iff_mem,beq_iff_eq] at h
  rcases h with (rfl | m) | ⟨a,ma,b,mb,c,mc,rfl⟩
  · exact Innovations.zero _
  · exact generator m
  · exact Innovations.add (Innovations.add (generator ma) (generator mb)) (generator mc)

/-- The listed ranks are exact, witnessed by independent spanning subsets. -/
theorem rank_exact (s : i ∈ positions) :
    ∃ L : List Mask, L.length = rank i ∧ L ⊆ external i ∧ (Innovations.sums L).Nodup ∧
      external i ⊆ Innovations.sums L := by
  obtain ⟨len,out,nz,t⟩ := certificate i s
  refine ⟨(selected i).map (outside i), by rw [List.length_map,len],?_,independent t,?_⟩
  · intro y my
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp my
    exact List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨out m,List.all_eq_true.mp nz x m⟩,rfl⟩
  · intro y my
    exact small_mem (List.all_eq_true.mp (covered i s) y my)

end MC.Cut.Strip.Fold.Triad.Multi
