import KeyFan
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}

open TwoHoles (axes in12 sumsContains)
open MC.Innovations (sums)
variable {K : Mask} {s t : Nat}

def chi (t : Nat) (x : Mask) : Bool :=
  x.getLsbD 1 ^^ x.getLsbD 9 ^^ x.getLsbD 17 ^^ x.getLsbD 25 ^^ x.getLsbD t

theorem chiVisible {t : Nat} (mt : t ∈ axes 1) :
    ((outputs.filter (fun x => !quiet x)).filter (chi t)).length = 1 :=
  (show ∀ i ∈ axes 1, ((outputs.filter (fun x => !quiet x)).filter (chi i)).length = 1
    by native_decide) t mt

theorem chiXor (t : Nat) (x y : Mask) : chi t (x ^^^ y) = (chi t x ^^ chi t y) := by
  simp only [chi,BitVec.getLsbD_xor]
  bv_decide

theorem chiRow (ms : s ∈ axes 1) (mt : t ∈ axes 1) : chi s (row t) = (s == t) :=
  (show ∀ i ∈ axes 1, ∀ j ∈ axes 1, chi i (row j) = (i == j) by native_decide) s ms t mt

theorem chiCut (mt : t ∈ axes 1) (x : Mask) : chi t (cut12 x) = chi t x := by
  have e : (in12.getLsbD t) = true := (show ∀ i ∈ axes 1, (in12.getLsbD i) = true by native_decide) t mt
  simp only [chi,cut12,BitVec.getLsbD_and,e,Bool.and_true]
  unfold in12 stripe;bv_decide

theorem chiReadWire (p : Computes F) (m : x ∈ keyReads F K) : x ∈ wires F ∧ key x = K := by
  rcases List.mem_append.mp m with h|h
  · obtain ⟨g,w,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,q⟩ := List.mem_filter.mp w
    have parents {G : List Gate} (f : wellFormed G) (u : g ∈ G) : g.1 ∈ wires G ∧ g.2 ∈ wires G := by
      induction G with
      | nil => contradiction
      | cons a G ih =>
        obtain ⟨⟨l,r⟩,s⟩ := wf_cons.mp f
        rw [wires_cons]
        rcases List.mem_cons.mp u with rfl|j
        · exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r⟩
        exact ⟨List.mem_cons_of_mem _ (ih s j).1,List.mem_cons_of_mem _ (ih s j).2⟩
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp q).2 with a|a
    · rw [portK,if_pos (beq_iff_eq.mp a)]
      exact ⟨(parents p.1 i).1,beq_iff_eq.mp a⟩
    unfold portK
    split
    · exact ⟨(parents p.1 i).1,by assumption⟩
    exact ⟨(parents p.1 i).2,beq_iff_eq.mp a⟩
  obtain ⟨a,b⟩ := List.mem_filter.mp h
  exact ⟨p.2 x a,beq_iff_eq.mp b⟩

theorem chiRowSpan (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (mt : t ∈ axes 1) : cut12 (row t) ∈ sums ((keyReads F K).map cut12) := by
  obtain ⟨m,q⟩ := (show ∀ j ∈ axes 1, row j ∈ outputs ∧ ¬quiet (row j) by native_decide) t mt
  by_cases e : key (row t) = K
  · apply sumsContains
    apply List.mem_map_of_mem
    exact List.mem_append_right _ (List.mem_filter.mpr ⟨m,beq_iff_eq.mpr e⟩)
  exact outsideKeySpan12 p.1 h (fun _ w => sumsContains (List.mem_map_of_mem
    (List.mem_append_left _ (List.mem_map_of_mem w)))) (p.2 _ m) q e

private theorem hitReader {A : Word} (f : Mask → Bool) (z : f 0 = false)
    (add : ∀ x y, f (x ^^^ y) = (f x ^^ f y)) (m : x ∈ sums (A.map cut12)) (a : f x) :
    ∃ y ∈ A, f (cut12 y) := by
  induction A generalizing x with
  | nil =>
    have e : x = 0 := List.mem_singleton.mp m
    rw [e,z] at a
    contradiction
  | cons b A ih =>
    by_cases h : f (cut12 b)
    · exact ⟨b,List.mem_cons_self,h⟩
    suffices ∃ y ∈ A, f (cut12 y) by
      obtain ⟨y,w,k⟩ := this
      exact ⟨y,List.mem_cons_of_mem _ w,k⟩
    rcases List.mem_append.mp m with j|j
    · exact ih j a
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp j
    rw [add] at a
    exact ih k (by simpa [h] using a)

theorem chiTriplesRead (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (n : ∀ t ∈ axes 1, ((keyReads F K).filter (chi t)).length ≤ 1)
    (t : Nat) (mt : t ∈ axes 1) :
    ∃ x ∈ keyReads F K, nib 1 x = nib 1 (row t) := by
  have m := chiRowSpan p h mt
  obtain ⟨x,w,b⟩ := hitReader (chi t) (by simp [chi]) (chiXor t) m
    (by rw [chiCut mt,chiRow mt mt];simp)
  rw [chiCut mt] at b
  have uniq {i : Nat} (mi : i ∈ axes 1) {u v : Mask} (j : u ∈ keyReads F K)
      (a : chi i u) (k : v ∈ keyReads F K) (c : chi i v) : u = v := by
    have one := n i mi
    have l : u ∈ (keyReads F K).filter (chi i) := List.mem_filter.mpr ⟨j,a⟩
    have r : v ∈ (keyReads F K).filter (chi i) := List.mem_filter.mpr ⟨k,c⟩
    have := List.length_pos_of_mem l
    obtain ⟨z,d⟩ := List.length_eq_one_iff.mp
      (show ((keyReads F K).filter (chi i)).length = 1 by omega)
    rw [d] at l r
    exact (List.mem_singleton.mp l).trans (List.mem_singleton.mp r).symm
  have patch (i : Nat) (mi : i ∈ axes 1) : chi i x = chi i (row t) := by
    rw [chiRow mi mt]
    by_cases e : i = t
    · simp [e,b]
    rw [beq_eq_false_iff_ne.mpr e]
    apply Bool.eq_false_iff.mpr
    intro v
    obtain ⟨y,j,a⟩ := hitReader (fun z => chi i z ^^ chi t z) (by simp [chi])
      (by intro y z; dsimp only;rw [chiXor,chiXor];bv_decide) m
      (by dsimp only;rw [chiCut mi,chiCut mt,chiRow mi mt,chiRow mt mt,beq_eq_false_iff_ne.mpr e];simp)
    rw [chiCut mi,chiCut mt] at a
    by_cases c : chi i y
    · rw [uniq mi j c w v,v,b] at a
      contradiction
    have d : chi t y := by simpa [c] using a
    exact c ((uniq mt j d w b).symm ▸ v)
  refine ⟨x,w,?_⟩
  have r := patch 1 (by decide)
  have u := patch 9 (by decide)
  have v := patch 17 (by decide)
  have z := patch 25 (by decide)
  unfold chi at r u v z
  unfold nib
  bv_decide

theorem chiTriples (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (n : ∀ t ∈ axes 1, ((keyReads F K).filter (chi t)).length ≤ 1)
    (t : Nat) (mt : t ∈ axes 1) :
    ∃ x ∈ wires F, key x = K ∧ nib 1 x = nib 1 (row t) := by
  obtain ⟨x,w,b⟩ := chiTriplesRead p h n t mt
  exact ⟨x,(chiReadWire p w).1,(chiReadWire p w).2,b⟩
end MC.Cut.Strip.Fold.Triad.Exterior
