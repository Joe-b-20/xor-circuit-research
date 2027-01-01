import Eight

namespace MC.Cut.Strip.Fold.Triad.MaskBound
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {M : Mask} {i : Nat}

def joining (_F : List Gate) (M : Mask) (g : Gate) : Bool :=
  decide ((g.1 &&& M = 0 ∨ g.2 &&& M = 0) ∧
    val g &&& M ≠ 0)

def outside (M : Mask) (x : Mask) : Mask := x &&& ~~~(M)

private def generators (F : List Gate) (M : Mask) : List Mask :=
  (F.filter (joining F M)).map (fun g => outside M (val g))

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem propagation (p : Valid F)
    (pure : inputs.all (fun x => x &&& M == 0 || x &&& M == x) = true) (m : x ∈ wires F) :
    x &&& M ≠ 0 → outside M x ∈ Innovations.sums (generators F M) := by
  apply ancestors (P := fun y =>
    y &&& M ≠ 0 → outside M y ∈ Innovations.sums (generators F M)) p.ok.1 _ _ m
  · intro y my _ z
    have h := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp pure _ my)).resolve_left
      (fun v => z (beq_iff_eq.mp v)))
    rw [show outside M y = 0 by unfold outside;bv_decide]
    exact Innovations.zero _
  · intro g mg left right nz
    by_cases z : g.1 &&& M = 0 ∨ g.2 &&& M = 0
    · have w : g ∈ F.filter (joining F M) :=
        List.mem_filter.mpr ⟨mg,decide_eq_true ⟨z,nz⟩⟩
      exact generator (List.mem_map.mpr ⟨g,w,rfl⟩)
    have a := left (fun h => z (.inl h))
    have b := right (fun h => z (.inr h))
    rw [show outside M (val g) = outside M g.1 ^^^ outside M g.2 by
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



def proj (M : Mask) : Code Mask where
  key x := x &&& M
  blank := 0
  cancel x y := by bv_decide

def wanted (M : Mask) := (outputs.filter (fun x => x &&& M != 0)).map (proj M).key

def active (M : Mask) (g : Gate) := val g &&& M != 0

def supports (M : Mask) (B : List Nat) (n : Nat) :=
  let L := B.map row
  inputs.all (fun x => x &&& M == 0 || x &&& M == x) = true ∧
  L.all (outputs.contains ·) = true ∧ L.all (fun x => x &&& M != 0) = true ∧
  triangular (L.map (outside M)) = true ∧
  (wanted M).Nodup ∧ (proj M).blank ∉ wanted M ∧
  (wanted M).all (fun x => !(inputs.map (proj M).key).contains x) = true ∧
  n = L.length + (wanted M).length

instance (M : Mask) (B : List Nat) (n : Nat) : Decidable (supports M B n) := by
  unfold supports;infer_instance

theorem join {B : List Nat} {n : Nat} (p : Valid F) (h : supports M B n) :
    (B.map row).length ≤ (F.filter (joining F M)).length := by
  obtain ⟨pure,out,nz,t,_⟩ := h
  have nd := independent t
  have incl : Innovations.sums ((B.map row).map (outside M)) ⊆
      Innovations.sums (generators F M) := by
    apply Innovations.included
    intro y hy
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hy
    exact propagation p pure (p.ok.2 _ (List.contains_iff_mem.mp (List.all_eq_true.mp out _ m))) (bne_iff_ne.mp (List.all_eq_true.mp nz x m))
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map,
    generators, List.length_map, List.length_map] at bound
  rw [List.length_map]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem cover {B : List Nat} {n : Nat} (p : Valid F) (h : supports M B n) :
    wanted M ⊆ (F.filter (proj M).mix).map (fun g => (proj M).key (val g)) := by
  obtain ⟨_,_,_,_,_,ne,notin,_⟩ := h
  intro x a
  obtain ⟨y,t,rfl⟩ := List.mem_map.mp a
  exact (proj M).first p.ok.1 (p.ok.2 _ (List.mem_filter.mp t).1)
    (fun e => ne (e ▸ a)) (by simpa using List.all_eq_true.mp notin _ a)

theorem charge (M : Mask) (F : List Gate) :
    (F.filter (joining F M)).length + (F.filter (proj M).mix).length ≤ (F.filter (active M)).length := by
  suffices ∀ G : List Gate, (G.filter (joining F M)).length +
      (G.filter (proj M).mix).length ≤ (G.filter (active M)).length from this F
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : (proj M).mix g → active M g := by
      exact fun t => bne_iff_ne.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp t).2)
    have b : joining F M g → active M g := by exact fun t => bne_iff_ne.mpr (of_decide_eq_true t).2
    have d : (proj M).mix g → joining F M g → False := by
      simp [proj,Code.mix,Code.lit,joining]
      grind
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem bound {B : List Nat} {n : Nat} (p : Valid F) (h : supports M B n) : n ≤ (F.filter (active M)).length := by
  have a := join p h
  have b := subLen h.2.2.2.2.1 (cover p h)
  rw [List.length_map] at b
  have y := h.2.2.2.2.2.2.2
  have := charge M F
  omega

theorem boundPair {B : List Nat} {i j n : Nat} (p : Valid F) (h : supports (stripe i ||| stripe j) B n) :
    n ≤ (F.filter (Physical.activePair i j)).length := by
  have e : Physical.activePair i j = active (stripe i ||| stripe j) := by
    funext g
    simp only [Physical.activePair,Physical.active,active]
    bv_decide
  rw [e]
  exact bound p h

def verify (M : Mask) (B : List Nat) (n : Nat) := decide (supports M B n)

end MC.Cut.Strip.Fold.Triad.MaskBound
