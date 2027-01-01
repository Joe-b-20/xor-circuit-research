import ThirdTail
namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {g : Gate}
open Six
namespace TailRank
/-- For a feed gate use its quiet operand. For a stray gate use the result. -/
private def source (g : Gate) :=
  if act (val g) then if quiet g.1 then ext g.1 else ext g.2 else ext (val g)

private def generators (F : List Gate) :=
  (F.filter (fun g => feed g || stray g)).map source

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem source_mem (m : g ∈ F) (q : feed g || stray g) :
    source g ∈ Innovations.sums (generators F) :=
  generator (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,q⟩))

private theorem initial : inputs.all (fun x => quiet x || ext x == 0) := by native_decide

/-- Every nonquiet wire projects into the span of the recorded sources.
Quiet wires are charged only on entry to an active gate. -/
private theorem propagation (p : Valid F) (m : x ∈ wires F) :
    quiet x ≠ true → ext x ∈ Innovations.sums (generators F) := by
  apply ancestors (P := fun y =>
    quiet y ≠ true → ext y ∈ Innovations.sums (generators F)) p.ok.1 _ _ m
  · intro y my _ nq
    have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp initial _ my)).resolve_left nq
    rw [beq_iff_eq.mp h]
    exact Innovations.zero _
  · intro g mg a b nq
    by_cases k : act (val g) = true
    · have one : quiet g.1 = true → quiet g.2 ≠ true := by
        unfold quiet act val at *
        bv_decide
      rw [show ext (val g) = ext g.1 ^^^ ext g.2 by unfold ext val; bv_decide]
      by_cases l : quiet g.1 = true
      · have w := source_mem mg (by simp [feed,k,l])
        rw [source,if_pos k,if_pos l] at w
        exact Innovations.add w (b (one l))
      by_cases r : quiet g.2 = true
      · have w := source_mem mg (by simp [feed,k,r])
        rw [source,if_pos k,if_neg l] at w
        exact Innovations.add (a l) w
      exact Innovations.add (a l) (b r)
    by_cases e : ext (val g) = 0
    · rw [e]
      exact Innovations.zero _
    have h : high (val g) ≠ 0 := by
      intro u
      exact nq (by simp [quiet,k,u])
    have s : stray g = true := by
      apply Bool.and_eq_true_iff.mpr
      exact ⟨Bool.and_eq_true_iff.mpr ⟨by simp [k],bne_iff_ne.mpr e⟩,bne_iff_ne.mpr h⟩
    have w := source_mem mg (Bool.or_eq_true_iff.mpr (.inr s))
    rw [source,if_neg k] at w
    exact w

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



/-- Four triples in stripe 1, four in stripe 4 and three independent
pairs in stripe 2. -/
private def selected := primary (col 1) ++ primary (col 4) ++ (primary (col 3)).take 3

private theorem certificate :
    selected.length = 11 ∧ selected ⊆ outputs ∧
    selected.all (fun x => !quiet x) = true ∧
    triangular (selected.map ext) = true := by native_decide

private theorem vanishes {L : Word} {k : Nat} (h : ∀ x ∈ L, x &&& stripe k = 0)
    (m : x ∈ Innovations.sums L) : x &&& stripe k = 0 := by
  induction L generalizing x with
  | nil => simp [Innovations.sums] at m; rw [m]; exact BitVec.zero_and
  | cons y ys ih =>
    have t : ∀ z ∈ ys, z &&& stripe k = 0 := fun z mz => h z (List.mem_cons_of_mem _ mz)
    rcases List.mem_append.mp m with l | r
    · exact ih t l
    · obtain ⟨b,mb,rfl⟩ := List.mem_map.mp r
      have u := ih t mb
      have v := h y List.mem_cons_self
      bv_decide


variable {y : Mask}

private theorem adjoin {L : Word} (d : (Innovations.sums L).Nodup)
    (a : x ∉ Innovations.sums L) : (Innovations.sums (x::L)).Nodup := by
  simp only [Innovations.sums]
  apply List.nodup_append.mpr
  refine ⟨d, List.pairwise_map.mpr (List.Pairwise.imp (fun h e => h ((BitVec.xor_right_inj x).mp e)) d),?_⟩
  intro u m v n e
  obtain ⟨b,h,rfl⟩ := List.mem_map.mp n
  apply a
  rw [show x = u ^^^ b by bv_decide]
  exact Innovations.add m h


def marked (F : List Gate) (a : Mask) :=
  ∃ x ∈ Innovations.sums (generators F), x &&& stripe 5 = a &&& stripe 5

theorem pairMarked (p : Valid F) (m : x ∈ wires F) (q : quiet x ≠ true)
    (n : y ∈ wires F) (r : quiet y ≠ true) : marked F (x ^^^ y) := by
  exact ⟨_,Innovations.add (propagation p m q) (propagation p n r),by unfold ext stripe;bv_decide⟩

theorem threeImpossible (p : Valid F) (c : fees F ≤ 13)
    (m : marked F 0x20203010) (n : marked F 0x20301020) (u : marked F 0x30102020) : False := by
  obtain ⟨x,m,hx⟩ := m
  obtain ⟨y,n,hy⟩ := n
  obtain ⟨z,u,hz⟩ := u
  obtain ⟨len,out,nq,t⟩ := certificate
  have nd := independent t
  have off : (selected.map ext).all (fun z => z &&& stripe 5 == 0) := by native_decide
  have e {u : Mask} (i : u ∈ Innovations.sums (selected.map ext)) : u &&& stripe 5 = 0 :=
    vanishes (L:=selected.map ext) (k:=5)
      (fun _ j => beq_iff_eq.mp (List.all_eq_true.mp off _ j)) i

  have ad : x ∉ Innovations.sums (selected.map ext) := by
    intro i; have := e i; unfold stripe at hx this; bv_decide
  have bd : y ∉ Innovations.sums (x :: selected.map ext) := by
    intro i
    rcases List.mem_append.mp i with j|j
    · have := e j; unfold stripe at hy this; bv_decide
    obtain ⟨s,h,eq⟩ := List.mem_map.mp j
    have := e h
    unfold stripe at hy hx this; bv_decide
  have cd : z ∉ Innovations.sums (y :: x :: selected.map ext) := by
    intro i
    have y' : ∀ v ∈ Innovations.sums (x :: selected.map ext),
        v &&& stripe 5 = 0 ∨ v &&& stripe 5 = x &&& stripe 5 := by
      intro v h
      rcases List.mem_append.mp h with j|j
      · exact .inl (e j)
      obtain ⟨s,h,eq⟩ := List.mem_map.mp j
      have := e h
      right;bv_decide
    rcases List.mem_append.mp i with j|j
    · have := y' _ j; unfold stripe at hx hz this; bv_decide
    obtain ⟨s,h,eq⟩ := List.mem_map.mp j
    have := y' _ h
    unfold stripe at hx hy hz this; bv_decide
  have ind := adjoin (adjoin (adjoin nd ad) bd) cd
  have incl : Innovations.sums (z :: y :: x :: selected.map ext) ⊆ Innovations.sums (generators F) := by
    apply Innovations.included
    intro a k
    rcases List.mem_cons.mp k with rfl|k
    · exact u
    rcases List.mem_cons.mp k with rfl|k
    · exact n
    rcases List.mem_cons.mp k with rfl|k
    · exact m
    obtain ⟨v,h,rfl⟩ := List.mem_map.mp k
    exact propagation p (p.ok.2 _ (out h)) (by simpa using List.all_eq_true.mp nq v h)
  have bound := Sharing.length_le ind (fun _ h => incl h)
  rw [Innovations.sumsize, Innovations.sumsize,List.length_cons,List.length_cons,List.length_cons,List.length_map,len,
    generators,List.length_map] at bound
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  unfold fees at c
  omega
end TailRank
end MC.Cut.Strip.Fold.Triad.Fifth
