import SideOpening
import SideUse
namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
variable {F : List Gate} {x : Mask} {g : Gate} {i j : Nat}

def tuned (i j : Nat) (f : Nib → Nib) (x : Mask) :=
  (nib 7 x ^^^ f (nib j x)) ++ nib i x

private def linear (f : Nib → Nib) :=
  f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y

private def dot (c z : Nib) :=
  let x := c &&& z
  x.getLsbD 0 ^^ x.getLsbD 1 ^^ x.getLsbD 2 ^^ x.getLsbD 3

private def adjust (c m z : Nib) : Nib :=
  if dot c z then m else 0

private theorem hasSelector : ∀ u v : Nib, u ≠ 0 → u ≠ v →
    ∃ c : Nib, dot c u = true ∧ dot c v = false := by native_decide

private theorem isLinear (c m : Nib) : linear (adjust c m) := by
  constructor
  · unfold adjust dot;bv_decide
  intro x y;unfold adjust dot;bv_decide

private theorem extendPair (b b' m m' : Nib) (u : b ≠ 0) (r : b' ≠ b) :
    ∃ f : Nib → Nib, linear f ∧ f b = m ∧ (b' ≠ 0 → f b' = m') := by
  obtain ⟨c,a,d⟩ := hasSelector b b' u (Ne.symm r)
  by_cases v : b' = 0
  · exact ⟨adjust c m,isLinear c m,by simp [adjust,a],fun w => (w v).elim⟩
  obtain ⟨e,g,h⟩ := hasSelector b' b v r
  refine ⟨fun z => adjust c m z ^^^ adjust e m' z,?_,?_,?_⟩
  · obtain ⟨z,l⟩ := isLinear c m
    obtain ⟨z',l'⟩ := isLinear e m'
    exact ⟨by dsimp only;rw [z,z'];rfl,fun x y => by dsimp only;rw [l,l'];bv_decide⟩
  · simp [adjust,a,h]
  intro _;simp [adjust,d,g]

private theorem lowTarget : ∀ t : Nib, t ∉ [0,5,10,15] →
    ∃ h : Nib, h ++ t ∈ MC.Side.base ++ MC.Side.targets := by native_decide

private theorem freeHigh (u : Nib) : u ++ (0 : Nib) ∈ MC.Side.base :=
  (show ∀ a : Nib, a ++ (0 : Nib) ∈ MC.Side.base by native_decide) u

private def tunedAux (i j : Nat) (f : Nib → Nib) (g : Gate) :=
  live g && !(MC.Side.base ++ MC.Side.targets).contains (tuned i j f (val g))

private theorem tunedVal (i j : Nat) {f : Nib → Nib} (l : linear f) (g : Gate) :
    tuned i j f (val g) = tuned i j f g.1 ^^^ tuned i j f g.2 := by
  unfold tuned val
  rw [nibXor,nibXor,nibXor,l.2,BitVec.xor_append]
  bv_decide

private theorem tunedQuiet {f : Nib → Nib} (l : linear f)
    (s : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) (h : quiet x) :
    tuned i j f x = 0 := by
  have a : i = 0 ∨ i = 3 := by rcases s with ⟨a,_⟩|⟨a,_⟩;exact .inl a;exact .inr a
  have b : j = 0 ∨ j = 3 := by rcases s with ⟨_,b⟩|⟨_,b⟩;exact .inr b;exact .inl b
  have k := faceQuiet a h
  have d := faceQuiet b h
  unfold face at k d
  have m : nib j x = 0 := by bv_decide
  unfold tuned;rw [m,l.1];simpa using k

private theorem tunedInput {f : Nib → Nib} (l : linear f)
    (s : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) (h : x ∈ inputs) :
    tuned i j f x ∈ MC.Side.base := by
  have q : nib i x = 0 ∨ nib j x = 0 ∧ face i x ∈ MC.Side.base := by
    have p : inputs.all (fun y => decide (nib i y = 0 ∨ nib j y = 0 ∧ face i y ∈ MC.Side.base)) := by
      rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
    exact of_decide_eq_true (List.all_eq_true.mp p x h)
  unfold tuned;rcases q with a|⟨b,c⟩
  · rw [a];exact freeHigh _
  rw [b,l.1];simpa [face] using c

private theorem tunedTargets {f : Nib → Nib} (l : linear f)
    (s : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) :
    MC.Side.targets ⊆ outputs.map (tuned i j f) := by
  have e : MC.Side.targets ⊆ (outputs.filter (fun x => nib j x == 0)).map (face i) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro t m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp (e m)
  obtain ⟨h,z⟩ := List.mem_filter.mp h
  exact List.mem_map.mpr ⟨x,h,by rw [tuned,face,beq_iff_eq.mp z,l.1];simp⟩

private theorem tunedFive {f : Nib → Nib} (l : linear f) (p : Valid F)
    (s : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) :
    5 ≤ (F.filter (tunedAux i j f)).length := by
  let H := (F.filter (tunedAux i j f)).map fun g => tuned i j f (val g)
  suffices w : ∀ t ∈ MC.Side.targets, MC.Side.Reach H t by
    have := MC.Side.lower H w
    rwa [show H.length = (F.filter (tunedAux i j f)).length from List.length_map _] at this
  intro t m
  obtain ⟨x,k,rfl⟩ := List.mem_map.mp (tunedTargets l s m)
  apply ancestors (P:=fun y => MC.Side.Reach H (tuned i j f y)) p.ok.1 _ _ (p.ok.2 _ k)
  · intro y u _;exact .base (tunedInput l s u)
  intro g mg left right
  by_cases b : tuned i j f (val g) ∈ MC.Side.base
  · exact .base b
  by_cases a : quiet g.1
  · rw [tunedVal i j l,tunedQuiet l s a];simpa using right
  by_cases c : quiet g.2
  · rw [tunedVal i j l,tunedQuiet l s c];simpa using left
  rw [tunedVal i j l]
  apply MC.Side.Reach.step left right
  rw [←tunedVal i j l]
  by_cases d : tuned i j f (val g) ∈ MC.Side.targets
  · exact .inl d
  right
  have u : act (val g) := by
    have z : nib i (val g) ≠ 0 := by intro h;apply b;rw [tuned,h];exact freeHigh _
    apply bne_iff_ne.mpr
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold nib at z <;> unfold stripe <;> bv_decide
  have m : tunedAux i j f g := by simp [tunedAux,live,feed,u,a,c,b,d]
  exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,m⟩,rfl⟩

private theorem nonterminal {f : Nib → Nib} (l : linear f)
    (s : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)) (m : tunedAux i j f g) :
    live g ∧ ¬terminal g ∧ nib i (val g) ≠ 0 := by
  have z : tuned i j f (val g) ∉ MC.Side.base ++ MC.Side.targets := by
    intro h
    have := (Bool.and_eq_true_iff.mp m).2
    rw [List.contains_iff_mem.mpr h] at this;contradiction
  have n : nib i (val g) ≠ 0 := by
    intro e;apply z;rw [tuned,e];exact List.mem_append.mpr (.inl (freeHigh _))
  refine ⟨(Bool.and_eq_true_iff.mp m).1,?_,n⟩
  intro a
  have h : nib j (val g) = 0 ∧ face i (val g) ∈ MC.Side.targets := by
    simp only [terminal,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem] at a
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact a.2.resolve_right fun h => n h.1
    exact a.2.resolve_left fun h => n h.1
  apply z
  rw [tuned,h.1,l.1];apply List.mem_append.mpr;right;simpa [face] using h.2

theorem tuning (p : Valid F) (s : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
    (g g' : Gate) (u : nib j (val g) ≠ 0)
    (q : nib i (val g) ∉ [0,5,10,15]) (r : nib j (val g') ≠ nib j (val g))
    (v : nib i (val g') = 0 ∨ (nib j (val g') ≠ 0 ∧ nib i (val g') ∉ [0,5,10,15])) :
    ∃ P : Gate → Bool, (5 ≤ (F.filter P).length) ∧
      (∀ e, P e → live e ∧ ¬terminal e ∧ nib i (val e) ≠ 0) ∧ ¬P g ∧ ¬P g' := by
  obtain ⟨a,h⟩ := lowTarget _ q
  have w : ∃ b : Nib, b ++ nib i (val g') ∈ MC.Side.base ++ MC.Side.targets := by
    rcases v with z|⟨_,n⟩
    · rw [z];exact ⟨0,List.mem_append.mpr (.inl (freeHigh _))⟩
    exact lowTarget _ n
  obtain ⟨b,k⟩ := w
  obtain ⟨f,l,y,z⟩ := extendPair _ _ (nib 7 (val g) ^^^ a) (nib 7 (val g') ^^^ b) u r
  refine ⟨tunedAux i j f,tunedFive l p s,fun _ => nonterminal l s,?_,?_⟩
  · have e : tuned i j f (val g) ∈ MC.Side.base ++ MC.Side.targets := by
      rw [tuned,y,show nib 7 (val g) ^^^ (nib 7 (val g) ^^^ a) = a by bv_decide]
      exact h
    rw [tunedAux,List.contains_iff_mem.mpr e];simp
  have e : tuned i j f (val g') ∈ MC.Side.base ++ MC.Side.targets := by
    rcases v with v|⟨v,_⟩
    · rw [tuned,v];exact List.mem_append.mpr (.inl (freeHigh _))
    rw [tuned,z v,show nib 7 (val g') ^^^ (nib 7 (val g') ^^^ b) = b by bv_decide]
    exact k
  rw [tunedAux,List.contains_iff_mem.mpr e];simp
theorem tuneOne (p : Valid F) (s : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0))
    (g : Gate) (u : nib j (val g) ≠ 0) (q : nib i (val g) ∉ [0,5,10,15]) :
    ∃ P : Gate → Bool, (5 ≤ (F.filter P).length) ∧
      (∀ e, P e → live e ∧ ¬terminal e ∧ nib i (val e) ≠ 0) ∧ ¬P g := by
  have z (k : Nat) : nib k (val (0,0)) = 0 := by rw [show val (0,0) = 0#32 by decide];exact nib0 k
  obtain ⟨P,a,b,c,_⟩ := tuning p s g (0,0) u q (by rw [z];exact Ne.symm u) (.inl (z _))
  exact ⟨P,a,b,c⟩
end MC.Cut.Strip.Fold.Triad.Triple
