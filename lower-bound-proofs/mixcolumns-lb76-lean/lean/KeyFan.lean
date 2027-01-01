import CrossingCertificate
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

open TwoHoles (in12 sumsContains)
open MC.Innovations (sums)
variable {K : Mask}

def readsK (K : Mask) (g : Gate) := charged g && (key g.1 == K || key g.2 == K)
def portK (K : Mask) (g : Gate) := if key g.1 = K then g.1 else g.2
def keyReads (F : List Gate) (K : Mask) :=
  (F.filter (readsK K)).map (portK K) ++ outputs.filter (fun x => key x == K)
def hotReads (F : List Gate) (K : Mask) :=
  (keyReads F K).filter (fun x => x &&& in12 != 0)
def cut12 (x : Mask) := x &&& in12

private theorem cut12Add (x y : Mask) :
    cut12 (x ^^^ y) = cut12 x ^^^ cut12 y := by unfold cut12;bv_decide

theorem outsideKeySpan12 {A : Word} (wf : wellFormed F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (ports : ∀ g ∈ F.filter (readsK K), cut12 (portK K g) ∈ sums A)
    (m : x ∈ wires F) (v : ¬quiet x) (t : key x ≠ K) :
    cut12 x ∈ sums A := by
  revert v t
  apply ancestors (P := fun y => ¬quiet y → key y ≠ K → cut12 y ∈ sums A) wf _ _ m
  · intro y j _ u _
    have s : inputs.all (fun x => quiet x || cut12 x == 0) := by native_decide
    have k := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp s _ j)).resolve_left u
    rw [beq_iff_eq.mp k]
    exact Innovations.zero _
  intro g i a b v t
  have nv : key (val g) ≠ 0 := fun e => v ((keyZero _).mpr e)
  have eq : key (val g) = key g.1 ^^^ key g.2 := keyAdd _ _
  have cold : incoming g → cut12 (edge g) ∈ sums A := by
    intro w
    have z : cut12 (edge g) = 0 := by
      apply Classical.byContradiction
      exact fun n => t (h g (List.mem_filter.mpr ⟨i,w⟩) n)
    rw [z]
    exact Innovations.zero _
  rw [val,cut12Add]
  by_cases l : quiet g.1
  · have j := cold (by simp [incoming,v,l])
    rw [edge,if_pos l] at j
    rw [(keyZero _).mp l] at eq
    have eq : key (val g) = key g.2 := eq.trans BitVec.zero_xor
    exact Innovations.add j (b (fun q => nv (eq.trans ((keyZero _).mp q))) (fun q => t (eq.trans q)))
  by_cases r : quiet g.2
  · have j := cold (by simp [incoming,v,r])
    rw [edge,if_neg l] at j
    rw [(keyZero _).mp r] at eq
    have eq : key (val g) = key g.1 := eq.trans BitVec.xor_zero
    exact Innovations.add (a l (fun q => t (eq.trans q))) j
  have c : charged g := by simp [charged,incoming,v,l,r]
  apply Innovations.add
  · by_cases f : key g.1 = K
    · have j := ports g (List.mem_filter.mpr ⟨i,by simp [readsK,c,f]⟩)
      rwa [portK,if_pos f] at j
    exact a l f
  by_cases f : key g.2 = K
  · have j := ports g (List.mem_filter.mpr ⟨i,by simp [readsK,c,f]⟩)
    have d : key g.1 ≠ K := by
      intro e
      apply nv
      rw [eq,e,f,BitVec.xor_self]
      rfl
    rwa [portK,if_neg d] at j
  exact b r f

private def selected12 := primary (col 1) ++ (primary (col 3)).take 3

private theorem cert12 : selected12.length = 7 ∧ selected12 ⊆ outputs ∧
    selected12.all (fun x => !quiet x) = true ∧ (sums (selected12.map cut12)).Nodup := by
  native_decide

/-- Any spanning list for the reads of K on stripes 1,2 needs at least seven elements. -/
theorem fanRank {A : Word} (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K)
    (span : ∀ x ∈ keyReads F K, cut12 x ∈ sums A) :
    7 ≤ A.length := by
  obtain ⟨n,o,q,nd⟩ := cert12
  have u : sums (selected12.map cut12) ⊆ sums A := by
    apply Innovations.included
    intro y m
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
    by_cases e : key x = K
    · exact span _ (List.mem_append_right _ (List.mem_filter.mpr ⟨o j,beq_iff_eq.mpr e⟩))
    exact outsideKeySpan12 p.1 h (fun _ w =>
      span _ (List.mem_append_left _ (List.mem_map_of_mem w))) (p.2 _ (o j))
      (by simpa using List.all_eq_true.mp q x j) e
  have bound := Sharing.length_le nd (fun _ m => u m)
  rw [Innovations.sumsize, Innovations.sumsize, List.length_map, n] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

theorem fanSeven (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K) :
    7 ≤ (hotReads F K).length := by
  rw [← List.length_map (f := cut12)]
  apply fanRank p h
  intro x m
  by_cases z : cut12 x = 0
  · rw [z]
    exact Innovations.zero _
  exact sumsContains (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,bne_iff_ne.mpr z⟩))

theorem fanNotZero (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K) :
    K ≠ 0 := by
  intro z
  have impossible : ∀ x : Mask, key x ≠ 2 := by
    intro x
    unfold key stripe
    bv_decide
  have o : outputs.filter (fun x => key x == 2) = [] :=
    List.filter_eq_nil_iff.mpr (fun x _ j => impossible x (beq_iff_eq.mp j))
  have w : F.filter (readsK 2) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro g _
    simp [readsK]
    exact fun _ => ⟨impossible _,impossible _⟩
  have b := fanSeven (K := 2) p (by
    intro g m nz
    have v := (Bool.and_eq_true_iff.mp (List.mem_filter.mp m).2).1
    have q := (keyZero _).mpr ((h g m nz).trans z)
    simp [q] at v)
  rw [hotReads,keyReads,w,o] at b
  simp at b

theorem keyOutputBound (z : K ≠ 0) :
    (outputs.filter (fun x => key x == K)).length ≤ 1 := by
  have tab : outputs.all (fun x => key x == 0 ||
      decide ((outputs.filter (fun y => key y == key x)).length ≤ 1)) := by native_decide
  by_cases e : outputs.filter (fun x => key x == K) = []
  · simp [e]
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ e
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have k := List.all_eq_true.mp tab _ a
  rw [beq_iff_eq.mp b] at k
  exact of_decide_eq_true ((Bool.or_eq_true_iff.mp k).resolve_left (fun e => z (beq_iff_eq.mp e)))

def hotPort (K : Mask) (g : Gate) := (portK K g &&& in12 != 0) && readsK K g

theorem fanHotBound (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K) :
    6 ≤ (F.filter (hotPort K)).length := by
  have b := fanSeven p h
  have n := keyOutputBound (fanNotZero p h)
  have t := List.length_filter_le (fun x => x &&& in12 != 0)
    (outputs.filter (fun x => key x == K))
  rw [hotReads,keyReads,List.filter_append,List.length_append,List.filter_map,
    List.length_map,List.filter_filter] at b
  change 7 ≤ (F.filter (hotPort K)).length + _ at b
  omega

theorem fanBound (p : Computes F)
    (h : ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K) :
    6 ≤ (F.filter (readsK K)).length := by
  apply Nat.le_trans (fanHotBound p h)
  have t := List.length_filter_le (fun g => portK K g &&& in12 != 0) (F.filter (readsK K))
  rw [List.filter_filter] at t
  exact t
end MC.Cut.Strip.Fold.Triad.Exterior
