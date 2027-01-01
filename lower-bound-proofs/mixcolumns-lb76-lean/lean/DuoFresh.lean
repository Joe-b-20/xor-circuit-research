import SideTune
import JointHelpers
import MixedCatalog

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes Triple
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
variable {F K : List Gate} {g : Gate} {i j : Nat} {f : Nib → Nib}
variable {H : List MC.Side.Val}

private theorem lowTuned (i j : Nat) (f : Nib → Nib) (x : Mask) :
    MC.Side.Optimal.low (tuned j i f x) = nib j x := by
  unfold MC.Side.Optimal.low tuned
  bv_decide

private theorem tunedSum (i j : Nat) (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y) (g : Gate) :
    tuned j i f (val g) = tuned j i f g.1 ^^^ tuned j i f g.2 := by
  unfold tuned val
  rw [nibXor,nibXor,nibXor,lin,BitVec.xor_append]
  bv_decide

private theorem highBase (u : Nib) : u ++ (0 : Nib) ∈ MC.Side.base :=
  (show ∀ a : Nib, a ++ (0 : Nib) ∈ MC.Side.base by native_decide) u

private theorem inputBase {x : Mask} (s : Triple.Pair i j) (z : f 0 = 0) (m : x ∈ inputs) :
    tuned j i f x ∈ MC.Side.base := by
  have q : nib j x = 0 ∨ nib i x = 0 ∧ face j x ∈ MC.Side.base := by
    have p : inputs.all (fun y => decide (nib j y = 0 ∨ nib i y = 0 ∧ face j y ∈ MC.Side.base)) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    exact of_decide_eq_true (List.all_eq_true.mp p x m)
  unfold tuned
  rcases q with a|⟨b,c⟩
  · rw [a];exact highBase _
  rw [b,z];simpa [face] using c

private theorem activeNib {x : Mask} (s : Triple.Pair i j) (a : nib j x ≠ 0) : act x := by
  apply bne_iff_ne.mpr
  rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold nib at a <;> unfold stripe <;> bv_decide

private theorem quietTuned {x : Mask} (s : Triple.Pair i j) (z : f 0 = 0) (q : quiet x) :
    tuned j i f x = 0 := by
  have a : i = 0 ∨ i = 3 := s.imp And.left And.left
  have b : j = 0 ∨ j = 3 := s.symm.imp And.right And.right
  have k := faceQuiet a q
  have d := faceQuiet b q
  unfold face at k d
  have m : nib i x = 0 := by bv_decide
  unfold tuned;rw [m,z];simpa using d

/-- Trace the tuned values through a suffix of the program. A gate left out
of K either has a free result or copies one of its two projected inputs. -/
theorem tunedClosure {G : List Gate} (wf : wellFormed G) (sub : G ⊆ F)
    (s : Triple.Pair i j) (lin : f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (exc : ∀ g ∈ F, Triple.live g → nib j (val g) ≠ 0 → g ∉ K →
      (nib j g.1 = 0 ∧ tuned j i f g.1 = 0) ∨ (nib j g.2 = 0 ∧ tuned j i f g.2 = 0))
    (P : MC.Side.Val → Prop) (base : ∀ x ∈ MC.Side.base, P x)
    (step : ∀ g ∈ G, g ∈ K → P (tuned j i f g.1) → P (tuned j i f g.2) →
      P (tuned j i f (val g))) {x : Mask} (m : x ∈ wires G) : P (tuned j i f x) := by
  apply ancestors (P := fun y => P (tuned j i f y)) wf _ _ m
  · intro y u _;exact base _ (inputBase s lin.1 u)
  intro g mg left right
  by_cases b : nib j (val g) = 0
  · apply base;rw [tuned,b];exact highBase _
  by_cases a : quiet g.1
  · rw [tunedSum i j lin.2,quietTuned s lin.1 a];simpa using right
  by_cases c : quiet g.2
  · rw [tunedSum i j lin.2,quietTuned s lin.1 c];simpa using left
  by_cases k : g ∈ K
  · exact step g mg k left right
  have l : Triple.live g := by simp [Triple.live,Triple.feed,activeNib s b,a,c]
  rw [tunedSum i j lin.2]
  rcases exc _ (sub mg) l b k with ⟨_,e⟩|⟨_,e⟩
  · rw [e];simpa using right
  rw [e];simpa using left

theorem tunedReach (p : Valid F) (s : Triple.Pair i j)
    (lin : f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (exc : ∀ g ∈ F, Triple.live g → nib j (val g) ≠ 0 → g ∉ K →
      (nib j g.1 = 0 ∧ tuned j i f g.1 = 0) ∨ (nib j g.2 = 0 ∧ tuned j i f g.2 = 0))
    {x : Mask} (m : x ∈ wires F) :
    MC.Side.Reach (K.map (fun g => tuned j i f (val g))) (tuned j i f x) := by
  refine tunedClosure p.ok.1 (List.Subset.refl F) s lin exc
    (MC.Side.Reach (K.map (fun g => tuned j i f (val g)))) (fun _ a => .base a) ?_ m
  intro g _ k u v
  rw [tunedSum i j lin.2]
  apply MC.Side.Reach.step u v
  rw [←tunedSum i j lin.2]
  exact .inr (List.mem_map_of_mem k)

theorem mapUnique {α β : Type} {L : List α} {t : α → β} {a b : α}
    (nd : (L.map t).Nodup) (ma : a ∈ L) (mb : b ∈ L) (e : t a = t b) : a = b := by
  induction L with
  | nil => contradiction
  | cons x L ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp ma with rfl|ua <;> rcases List.mem_cons.mp mb with rfl|ub
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨_,ub,e.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨_,ua,e⟩)).elim
    exact ih nd.2 ua ub

private theorem prior (p : Valid F) (mg : g ∈ F) :
    ∃ G : List Gate, G ⊆ F ∧ g ∉ G ∧ wellFormed G ∧ g.1 ∈ wires G ∧ g.2 ∈ wires G := by
  obtain ⟨L,G,rfl⟩ := List.append_of_mem mg
  have pair : wellFormed (g::G) ∧ (g::G).Nodup := by
    have wf := p.ok.1
    have nd := MC.Dual.gatesND p.fr
    clear p mg
    induction L with
    | nil => exact ⟨wf,nd⟩
    | cons a L ih =>
      exact ih (wf_cons.mp wf).2 (List.nodup_cons.mp nd).2
  obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp pair.1
  exact ⟨G,fun _ m => List.mem_append_right _ (List.mem_cons_of_mem _ m),
    (List.nodup_cons.mp pair.2).1,w,a,b⟩

/-- Any gate with both low parents and low result nonzero is retained.
Injectivity on the retained list ensures its projected value is absent
from the entire earlier derivation of each operand. -/
theorem tunedFresh (p : Valid F) (s : Triple.Pair i j)
    (lin : f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (exc : ∀ g ∈ F, Triple.live g → nib j (val g) ≠ 0 → g ∉ K →
      (nib j g.1 = 0 ∧ tuned j i f g.1 = 0) ∨ (nib j g.2 = 0 ∧ tuned j i f g.2 = 0))
    (nd : (K.map (fun g => tuned j i f (val g))).Nodup)
    (pr : (K.map (fun g => tuned j i f (val g))).Perm (MC.Side.targets ++ H))
    (hbase : ∀ x ∈ MC.Side.targets ++ H, x ∉ MC.Side.base)
    {g : Gate} (mg : g ∈ F) (a : nib j g.1 ≠ 0) (b : nib j g.2 ≠ 0)
    (c : nib j (val g) ≠ 0) : MC.Side.Optimal.Fresh H (tuned j i f (val g)) := by
  have l : Triple.live g := by
    simp [Triple.live,Triple.feed,quiet,activeNib s a,activeNib s b,activeNib s c]
  have k : g ∈ K := by
    apply Classical.byContradiction
    intro n
    rcases exc _ mg l c n with h|h
    · exact a h.1
    exact b h.1
  have target := pr.mem_iff.mp (List.mem_map_of_mem k)
  obtain ⟨G,sub,earlier,wf,ma,mb⟩ := prior p mg
  let z := tuned j i f (val g)
  have ready {x : Mask} (m : x ∈ wires G) : MC.Side.Optimal.Avoid H z (tuned j i f x) := by
    apply tunedClosure wf sub s lin exc (MC.Side.Optimal.Avoid H z) _ _ m
    · intro x h
      exact .base h (fun e => hbase z target (e ▸ h))
    intro y v u r t
    have ne : tuned j i f (val y) ≠ z := by
      intro e
      exact earlier (mapUnique nd u k e ▸ v)
    have hit := List.mem_append.mp (pr.mem_iff.mp (List.mem_map_of_mem u))
    rw [tunedSum i j lin.2] at ne hit ⊢
    exact .step r t hit ne
  refine ⟨target,_,_,(tunedSum i j lin.2 g).symm,?_,?_,ready ma,ready mb⟩
  · rwa [lowTuned]
  rwa [lowTuned]

end MC.Cut.Strip.Fold.Triad.TwoGap
