import GatePath
import ExitBoundary
import LastColors
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoHoles
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {x : Mask} {g : Gate}

namespace ExitBasis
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


private theorem rowCertificate :
    selected.length = 14 ∧ selected ⊆ outputs ∧
    selected.all (fun x => !Triple.quiet x) = true ∧
    (primary (col 2)).all (fun x => triangular (exterior x :: selected.map exterior)) = true := by native_decide

/-- A return to a quiet second-column output supplies the fifteenth independent
direction beyond those already visible in nonquiet outputs. -/
theorem fromExit (p : Routes.Valid F) (mg : g ∈ exits2 F) {L : Word}
    (n : L.length ≤ 15) (span : ∀ x ∈ wires F, Triple.quiet x ≠ true → exterior x ∈ Innovations.sums L) :
    L.length = 15 ∧ (Innovations.sums L).Nodup := by
  obtain ⟨h,k⟩ := List.mem_filter.mp mg
  obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp k
  have t := List.contains_iff_mem.mp (show (primary (col 2)).contains (val g) from u)
  have e := quietSame2 t
  obtain ⟨a,b⟩ := Flow.parents p h
  have z : Triple.quiet g.1 ≠ true := by simpa using v
  have w : Triple.quiet g.2 ≠ true := fun j => z (e.trans j)
  have extra : exterior (val g) ∈ Innovations.sums L := by
    rw [show exterior (val g) = exterior g.1 ^^^ exterior g.2 by unfold exterior val;bv_decide]
    exact Innovations.add (span _ a z) (span _ b w)
  obtain ⟨len,out,nq,tab⟩ := rowCertificate
  have nd := independent (List.all_eq_true.mp tab _ t)
  have inc : Innovations.sums (exterior (val g) :: selected.map exterior) ⊆ Innovations.sums L := by
    apply Innovations.included
    intro y hy
    rcases List.mem_cons.mp hy with rfl|j
    · exact extra
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp j
    exact span _ (p.ok.2 _ (out m)) (by simpa using List.all_eq_true.mp nq x m)
  have bound := Sharing.length_le nd (fun _ m => inc m)
  rw [Innovations.sumsize,Innovations.sumsize,List.length_cons,List.length_map,len] at bound
  have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound
  have eq : L.length = 15 := by omega
  refine ⟨eq,MC.Dense.tightND nd inc ?_⟩
  rw [Innovations.sumsize,Innovations.sumsize,List.length_cons,List.length_map,len,eq]
end ExitBasis

theorem nodup15 (p : Routes.Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3])
    (r : routedCost F ≤ 96) {L : Word} (n : L.length ≤ 15)
    (span : ∀ x ∈ wires F, Triple.quiet x ≠ true → exterior x ∈ Innovations.sums L) :
    L.length = 15 ∧ (Innovations.sums L).Nodup := by
  obtain ⟨_,_,_,_,_,_,_,_,e,_⟩ := tight96 p l s r
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (show 0 < (primary (col 2)).length by decide)
  obtain ⟨g,k,_⟩ := List.mem_map.mp (e m)
  exact ExitBasis.fromExit p k n span

#print axioms nodup15
end
end MC.Cut.Strip.Fold.Triad.Exterior
