import HybridReplay

namespace MC.Cut.Strip.Fold.Triad.Hybrid
open MC.Sharing Classical
open Exterior (key keyZero keyAdd bucket)
open MC.QuietGauge (root fits charged blocked)
open Seventh (incoming)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F P : List Gate} {D : Word} {x k : Mask} {g : Gate}

def uniqueAt (F : List Gate) (k : Mask) : Prop :=
  ∀ x y, root F x → root F y → key x = k → key y = k → x = y

private theorem prior (w : wellFormed P) (m : x ∈ wires P) (n : key x ≠ 0) :
    ∃ y ∈ wires P, root P y ∧ key y = key x := by
  induction P generalizing x with
  | nil => exact ⟨x,m,.inl m,rfl⟩
  | cons g P ih =>
    obtain ⟨⟨l,r⟩,h⟩ := wf_cons.mp w
    have keep (y : Mask) (a : y ∈ wires P) (b : key y = key x) :
        ∃ z ∈ wires (g::P), root (g::P) z ∧ key z = key x := by
      obtain ⟨z,d,t,e⟩ := ih h a (by rw [b];exact n)
      refine ⟨z,List.mem_cons_of_mem _ d,?_,e.trans b⟩
      rcases t with u|⟨f,p,q,j⟩
      · exact .inl u
      exact .inr ⟨f,List.mem_cons_of_mem _ p,q,j⟩
    rcases List.mem_cons.mp m with rfl|v
    · by_cases a : key g.1 = 0
      · exact keep _ r (by rw [val,keyAdd,a];bv_decide)
      by_cases b : key g.2 = 0
      · exact keep _ l (by rw [val,keyAdd,b];bv_decide)
      exact ⟨_,List.mem_cons_self,.inr ⟨g,List.mem_cons_self,⟨a,b,n⟩,rfl⟩,rfl⟩
    exact keep _ v rfl

private theorem legalMove (w : wellFormed P) (sub : g::P ⊆ F)
    (n : key (val g) ≠ 0) (u : uniqueAt F (key (val g))) (d : ¬incoming g) :
    bucket P (key (val g)) = [] ∨ val g ∈ wires P := by
  by_cases empty : bucket P (key (val g)) = []
  · exact .inl empty
  right
  obtain ⟨x,m⟩ := List.exists_mem_of_ne_nil _ empty
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have q := beq_iff_eq.mp b
  obtain ⟨y,v,r,e⟩ := prior w a (by rw [q];exact n)
  have ry : root F y := by
    rcases r with l|⟨f,j,o,t⟩
    · exact .inl l
    exact .inr ⟨f,sub (List.mem_cons_of_mem _ j),o,t⟩
  have c : charged MC.QuietGauge.activeBits g := by
    apply (MC.QuietGauge.chargedIff g).mp
    simp only [Exterior.charged,Bool.and_eq_true,Bool.not_eq_true',←Bool.not_eq_true,keyZero]
    exact ⟨n,d⟩
  have rv : root F (val g) := .inr ⟨g,sub List.mem_cons_self,c,rfl⟩
  rw [u _ _ rv ry rfl (e.trans q)]
  exact v

/-- Any additive substitution preserving free input values is legal inside
    blocked cones. It need not coincide with the centres chosen elsewhere. -/
structure Fallback where
  offset : Mask → Mask
  zero : offset 0 = 0
  add : ∀ x y, offset (x ^^^ y) = offset x ^^^ offset y
  init : ∀ x ∈ inputs, MC.QuietGauge.free (x ^^^ offset (key x))

def keep : Fallback where
  offset := fun _ => 0
  zero := rfl
  add := by intro x y;simp
  init := fun _ m => .inr (by simpa using m)

def project : Fallback where
  offset := id
  zero := rfl
  add := fun _ _ => rfl
  init := by
    intro x m
    have t : inputs.all (fun x => decide (x ^^^ key x = 0 ∨ x ^^^ key x ∈ inputs)) := by
      native_decide
    have h := of_decide_eq_true (List.all_eq_true.mp t x m)
    exact h

/-- Any selection of fixed centres on keys outside the blocked set. -/
private def point (f : Fallback) (F : List Gate) (k : Mask) : Mask :=
  if h : blocked F k then f.offset k else
    Classical.choose (show ∃ c, fits F k c from
      Classical.byContradiction (fun a => h (.bad k a)))

private theorem pointAt (f : Fallback) (h : blocked F k) : point f F k = f.offset k := dif_pos h
private theorem pointFits (f : Fallback) (h : ¬blocked F k) : fits F k (point f F k) := by
  rw [point,dif_neg h]
  exact Classical.choose_spec _

/-- A single centre is sufficient at colliding keys admitting a common
    radius-one ball. Keys with one root value can move their centre.
    Blocked keys use a common linear substitution only where demanded. -/
def pick (f : Fallback) (F : List Gate) : Choice where
  moving k := decide (¬blocked F k ∧ uniqueAt F k)
  offset := point f F
  rest := fun h => (of_decide_eq_true h).1 .bottom
  zero := (pointAt f .bottom).trans f.zero
  init := by
    intro y m
    by_cases b : blocked F (key y)
    · rw [pointAt f b]
      exact f.init _ m
    exact pointFits f b y (.inl m) rfl

private theorem still (f : Fallback) (b : blocked F k) : ¬(pick f F).moving k :=
  fun h => (of_decide_eq_true h).1 b

private theorem fixedLaw (f : Fallback) (m : g ∈ F) (s : ¬(pick f F).moving (key (val g)))
    (h : need (pick f F) g D) :
    key (val g) = 0 ∨ (¬(pick f F).moving (key g.1) ∧
      ¬(pick f F).moving (key g.2) ∧ MC.QuietGauge.coherent (image (pick f F)) g) := by
  by_cases z : key (val g) = 0
  · exact .inl z
  right
  by_cases l : key g.1 = 0
  · have e : key (val g) = key g.2 := by rw [val,keyAdd,l];bv_decide
    refine ⟨by rw [l];exact (pick f F).rest,by rwa [←e],?_⟩
    unfold MC.QuietGauge.coherent image
    rw [l,e,(pick f F).zero,val];bv_decide
  by_cases r : key g.2 = 0
  · have e : key (val g) = key g.1 := by rw [val,keyAdd,r];bv_decide
    refine ⟨by rwa [←e],by rw [r];exact (pick f F).rest,?_⟩
    unfold MC.QuietGauge.coherent image
    rw [r,e,(pick f F).zero,val];bv_decide
  have c : charged MC.QuietGauge.activeBits g := ⟨l,r,z⟩
  by_cases b : blocked F (key (val g))
  · have u : blocked F (key g.1) := .left g m c b
    have v : blocked F (key g.2) := .right g m c b
    refine ⟨still f u,still f v,?_⟩
    change val g ^^^ point f F (key (val g)) =
      (g.1 ^^^ point f F (key g.1)) ^^^ (g.2 ^^^ point f F (key g.2))
    rw [pointAt f b,pointAt f u,pointAt f v,val,keyAdd,f.add];bv_decide
  rw [need,if_neg s] at h
  exact False.elim (h.2 (pointFits f b _ (.inr ⟨g,m,c,rfl⟩) rfl))

theorem pickValid (f : Fallback) (w : wellFormed F) (D : Word) : valid (pick f F) F D := by
  suffices ∀ P : List Gate, P ⊆ F → wellFormed P → ∀ E, valid (pick f F) P E from
    this F (List.Subset.refl _) w D
  intro P
  induction P with
  | nil => exact fun _ _ _ => True.intro
  | cons g P ih =>
    intro sub wf E
    have t := (wf_cons.mp wf).2
    refine ⟨ih (List.cons_subset.mp sub).2 t _,?_⟩
    split
    next h =>
      obtain ⟨n,u⟩ := of_decide_eq_true h
      exact fun _ i => legalMove t sub (fun e => n (e.symm ▸ blocked.bottom)) u i
    next h => exact fixedLaw f (sub List.mem_cons_self) h

theorem everyFallback (ok : Computes F) (f : Fallback) :
    34 + saved (pick f F) F ≤ F.length := physical ok (pickValid f ok.1 _)

def canonical (F : List Gate) := pick keep F

theorem canonicalValid (w : wellFormed F) (D : Word) : valid (canonical F) F D :=
  pickValid keep w D

/-- Unconditional. The same selected choice works even if many roots repeat. -/
theorem universal (ok : Computes F) :
    34 ≤ cost (canonical F) F QuietMap.targets ∧ 34 + saved (canonical F) F ≤ F.length :=
  ⟨lower ok (canonicalValid ok.1 _), physical ok (canonicalValid ok.1 _)⟩

end
end MC.Cut.Strip.Fold.Triad.Hybrid
