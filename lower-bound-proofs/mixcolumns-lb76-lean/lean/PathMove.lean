import PathSplit
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
def cheap (s : Nib) (U : List Nib) := s ∈ [0,1,2,4,8] ∨ s ∈ U

def known (T : List (Nib × Mask)) (U : List Nib) := ∀ a ∈ T, cheap a.1 U

theorem cheap0 (U : List Nib) : cheap 0 U := .inl List.mem_cons_self

def atX (x : Mask) (T : List (Nib × Mask)) := T.filter fun a => a.2 == x

theorem massHit (x : Mask) (T : List (Nib × Mask)) : mass (atX x T) = hit x T := by
  unfold mass atX hit
  induction T with
  | nil => rfl
  | cons a t ih =>
    obtain ⟨s,y⟩ := a
    rw [List.filter_cons,observe]
    split <;> simp only [observe,if_true,ih,zeros]

theorem smallCheap (h : known T U) (l : T.length < 2) : cheap (mass T) U := by
  match T with
  | [] => exact cheap0 U
  | [(s,x)] =>
    have a : cheap s U := h _ List.mem_cons_self
    simpa only [mass,observe,if_true,zerosR] using a
  | _::_::_ => simp at l;omega

def moved (x y : Mask) (T : List (Nib × Mask)) :=
  if hit x T = 0 then rest x T else (hit x T,y)::rest x T

theorem moveStep (x y : Mask) (m : mass T = 0) (h : known T U) :
    ∃ V : List Nib, U ⊆ V ∧ known (moved x y T) V ∧ cheap (hit x T) V ∧
      V.length + ((moved x y T).length - 3) ≤ U.length + (T.length - 3) := by
  have r : known (rest x T) U := fun _ j => h _ (List.mem_filter.mp j).1
  have z : (atX x T).length + (rest x T).length = T.length := by
    clear m h r
    unfold atX rest
    induction T with
    | nil => rfl
    | cons a t ih =>
      rw [List.filter_cons,List.filter_cons]
      cases v : a.2 == x <;> simp only [bne,v,Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,List.length_cons] at ih ⊢ <;> omega
  by_cases e : hit x T = 0
  · rw [moved,if_pos e]
    exact ⟨U,List.Subset.refl _,r,by rw [e];exact cheap0 U,by omega⟩
  have t : 1 ≤ (atX x T).length := by
    apply Nat.le_of_not_gt;intro a
    have q : atX x T = [] := List.eq_nil_of_length_eq_zero (by omega)
    rw [←massHit,q] at e
    exact e rfl
  rw [moved,if_neg e,List.length_cons]
  by_cases c : cheap (hit x T) U
  · refine ⟨U,List.Subset.refl _,?_,c,by omega⟩
    intro a ma;rcases List.mem_cons.mp ma with rfl|w
    · exact c
    exact r _ w
  have j : 2 ≤ (atX x T).length := by
    apply Nat.le_of_not_gt;intro a;apply c
    rw [←massHit]
    exact smallCheap (fun _ j => h _ (List.mem_filter.mp j).1) a
  have v : 2 ≤ (rest x T).length := by
    apply Nat.le_of_not_gt;intro a;apply c
    have eq : hit x T = mass (rest x T) := by
      unfold mass at m ⊢
      rw [splitRead _ x T,if_pos rfl] at m
      bv_decide
    rw [eq]
    exact smallCheap r a
  refine ⟨hit x T :: U,List.subset_cons_of_subset _ (List.Subset.refl _),?_,
    .inr List.mem_cons_self,by rw [List.length_cons];omega⟩
  intro a ma;rcases List.mem_cons.mp ma with rfl|w
  · exact .inr List.mem_cons_self
  exact (r _ w).imp_right (List.mem_cons_of_mem _)

theorem moveRead {b : Mask → Bool} (eq : b x = b y) :
    observe b (moved x y T) = observe b T := by
  rw [splitRead b x T,moved]
  split
  · rename_i h
    rw [h,ite_self,zeros]
  rw [observe,eq]

theorem moveSub (one : single k) (x y : Mask) (T : List (Nib × Mask)) :
    subsum T k = chosen k (hit x T) (x ^^^ y) ^^^ subsum (moved x y T) k := by
  rw [splitSub one x T,moved,share]
  split
  · rename_i h
    rw [h];simp [chosen]
  rw [subsum_cons]
  bv_decide
end MC.Cut.Strip.Fold.Triad.Exterior
