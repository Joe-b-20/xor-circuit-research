import LastBound
import TrimTime
namespace MC.Cut.Strip.Fold.Triad.Seventh
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000

variable {F : List Gate} {x : Mask} {g : Gate}

open Triple
def extension6 (x : Mask) := x &&& (stripe 1 ||| stripe 2 ||| stripe 4 ||| stripe 6)
def incoming (g : Gate) := !quiet (val g) && (quiet g.1 || quiet g.2)

private def source (g : Gate) := if quiet g.1 then extension6 g.1 else extension6 g.2

private def generators (F : List Gate) :=
  (F.filter incoming).map source

private theorem generator {L : List Mask} (h : x ∈ L) : x ∈ Innovations.sums L := by
  induction L with
  | nil => simp at h
  | cons a as ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp h with rfl | m
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero as,BitVec.xor_zero⟩)
    · exact .inl (ih m)

private theorem source_mem (m : g ∈ F) (q : incoming g) :
    source g ∈ Innovations.sums (generators F) :=
  generator (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,q⟩))

private theorem initial : inputs.all (fun x => quiet x || extension6 x == 0) := by native_decide

/-- Every nonquiet wire projects into the span of the recorded sources.
Quiet wires are charged only on entry to an active gate. -/
private theorem propagation (p : Valid F) (m : x ∈ wires F) :
    quiet x ≠ true → extension6 x ∈ Innovations.sums (generators F) := by
  apply ancestors (P := fun y =>
    quiet y ≠ true → extension6 y ∈ Innovations.sums (generators F)) p.ok.1 _ _ m
  · intro y my _ nq
    have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp initial _ my)).resolve_left nq
    rw [beq_iff_eq.mp h]
    exact Innovations.zero _
  · intro g mg a b nq
    have one : quiet g.1 = true → quiet g.2 ≠ true := by
      intro m n
      apply nq
      simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at m n ⊢
      unfold val;bv_decide
    rw [show extension6 (val g) = extension6 g.1 ^^^ extension6 g.2 by unfold extension6 val; bv_decide]
    by_cases l : quiet g.1 = true
    · have w := source_mem mg (by simp [incoming,nq,l])
      rw [source,if_pos l] at w
      exact Innovations.add w (b (one l))
    by_cases r : quiet g.2 = true
    · have w := source_mem mg (by simp [incoming,nq,r])
      rw [source,if_neg l] at w
      exact Innovations.add (a l) w
    exact Innovations.add (a l) (b r)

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
pairs each in stripes 2 and 6. -/
private def selected := primary (col 1) ++ primary (col 4) ++ (primary (col 3)).take 3 ++ (primary (col 7)).take 3

private theorem certificate :
    selected.length = 14 ∧ selected ⊆ outputs ∧
    selected.all (fun x => !quiet x) = true ∧
    triangular (selected.map extension6) = true := by native_decide

theorem fourteen (p : Valid F) : 14 ≤ (F.filter incoming).length := by
  obtain ⟨len,out,nq,t⟩ := certificate
  have nd := independent t
  have incl : Innovations.sums (selected.map extension6) ⊆ Innovations.sums (generators F) := by
    apply Innovations.included
    intro y hy
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hy
    exact propagation p (p.ok.2 _ (out m)) (by simpa using List.all_eq_true.mp nq x m)
  have bound := Sharing.length_le nd (fun _ m => incl m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map, len,
    generators, List.length_map] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end MC.Cut.Strip.Fold.Triad.Seventh
