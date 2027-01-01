import GatePath
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
theorem zeros (a : Nib) : (0 : Nib) ^^^ a = a := by bv_decide
theorem zerosR (a : Nib) : a ^^^ (0 : Nib) = a := by bv_decide

def observe (b : Mask → Bool) : List (Nib × Mask) → Nib
  | [] => 0
  | (v,x)::L => (if b x then v else 0) ^^^ observe b L

def mass := observe (fun _ => true)
def balanced (T : List (Nib × Mask)) : Prop := ∀ x, observe (fun y => key y == x) T = 0
def hit (x : Mask) := observe (fun y => y == x)
def rest (x : Mask) (T : List (Nib × Mask)) := T.filter fun a => a.2 != x

def chosen (k s : Nib) (x : Mask) : Mask := if s &&& k = 0 then 0 else x

def single (k : Nib) : Prop := k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8

theorem combine (one : single k) (s t : Nib) (x : Mask) :
    chosen k (s ^^^ t) x = chosen k s x ^^^ chosen k t x := by
  unfold chosen
  unfold single at one
  unfold Nib Mask at *
  bv_decide

theorem share (k s : Nib) (x y : Mask) :
    chosen k s (x ^^^ y) = chosen k s x ^^^ chosen k s y := by
  unfold chosen;split <;> simp

theorem subsum_cons (k s : Nib) (x : Mask) (T : List (Nib × Mask)) :
    subsum ((s,x)::T) k = chosen k s x ^^^ subsum T k := rfl

theorem splitRead (b : Mask → Bool) (x : Mask) (T : List (Nib × Mask)) :
    observe b T = (if b x then hit x T else 0) ^^^ observe b (rest x T) := by
  unfold hit rest
  induction T with
  | nil => simp [observe]
  | cons a t ih =>
    obtain ⟨s,y⟩ := a
    by_cases h : y = x
    · subst y
      simp only [observe,List.filter_cons,bne_self_eq_false,beq_self_eq_true,if_true,
        Bool.false_eq_true,if_false]
      rw [ih];split <;> bv_decide
    · simp only [observe,List.filter_cons,show (y != x) = true from bne_iff_ne.mpr h,
        show (y == x) = false from beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,if_false,if_true]
      rw [ih];bv_decide

theorem splitSub (one : single k) (x : Mask) (T : List (Nib × Mask)) :
    subsum T k = chosen k (hit x T) x ^^^ subsum (rest x T) k := by
  unfold hit rest
  induction T with
  | nil => simp [observe,chosen]
  | cons a t ih =>
    obtain ⟨s,y⟩ := a
    by_cases h : y = x
    · subst y
      simp only [observe,List.filter_cons,bne_self_eq_false,beq_self_eq_true,if_true,
        Bool.false_eq_true,if_false,subsum_cons]
      rw [ih,combine one];bv_decide
    · simp only [observe,List.filter_cons,show (y != x) = true from bne_iff_ne.mpr h,
        show (y == x) = false from beq_eq_false_iff_ne.mpr h,Bool.false_eq_true,if_false,if_true,subsum_cons]
      rw [ih,zeros];bv_decide

theorem observe_none {b : Mask → Bool} (h : ∀ a ∈ T, b a.2 ≠ true) :
    observe b T = 0 := by
  induction T with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨s,y⟩ := a
    have z : b y ≠ true := h _ List.mem_cons_self
    rw [observe,if_neg z,ih (fun _ m => h _ (List.mem_cons_of_mem _ m))];rfl

def supported (T : List (Nib × Mask)) (R : Word) : Prop := ∀ a ∈ T, a.2 ∈ R

theorem vanish (n : (R.map key).Nodup) (w : supported T R) (b : balanced T)
    (one : single k) : subsum T k = 0 := by
  induction R generalizing T with
  | nil =>
    cases T with
    | nil => rfl
    | cons a t => exact (List.not_mem_nil (w a List.mem_cons_self)).elim
  | cons x xs ih =>
    obtain ⟨miss,nd⟩ := List.nodup_cons.mp n
    have w' : supported (rest x T) xs := by
      intro a m
      obtain ⟨u,v⟩ := List.mem_filter.mp m
      exact (List.mem_cons.mp (w _ u)).resolve_left (bne_iff_ne.mp v)
    have h : hit x T = 0 := by
      have z := b (key x)
      rw [splitRead _ x T,if_pos (beq_self_eq_true _),observe_none,zerosR] at z
      · exact z
      intro a m e
      exact miss (List.mem_map.mpr ⟨_,w' _ m,beq_iff_eq.mp e⟩)
    have b' : balanced (rest x T) := by
      intro y
      have z := b y
      rw [splitRead _ x T,h,ite_self,zeros] at z
      exact z
    rw [splitSub one x T,h,ih nd w' b']
    simp [chosen]
end MC.Cut.Strip.Fold.Triad.Exterior
