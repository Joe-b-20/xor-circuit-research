import SeparationResult
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable {F : List Gate} {g : Gate} {x y : Mask}
abbrev Code := BitVec 12
def code (x : Mask) : Code := nib 6 x ++ nib 5 x ++ nib 4 x
def goal : List Code := [227,214,188,121,3632,3424,3008,1936]
def thin (x : Code) := x &&& 15 = x ∨ x &&& 240 = x ∨ x &&& 3840 = x
instance thinDec (x : Code) : Decidable (thin x) := by unfold thin; infer_instance
def available (x : Code) := decide (thin x) || goal.contains x
def hits (x : Code) := goal.filter fun y => (x != 0) && available (x ^^^ y)
def pair (x y : Code) := if (hits x).length = 2 ∧ (hits y).length = 2 then [] else [x ^^^ y]
def series : List Code → List Code
  | [] => []
  | [x] => hits x
  | [x,y] => hits x ++ hits y ++ pair x y
  | [x,y,z] => hits x ++ hits y ++ hits z ++ pair x y ++ pair y z ++ pair x z
  | _ => goal

theorem goals : shortRows.map code = goal := by native_decide
theorem two : ∀ x : Code, (hits x).length ≤ 2 := by native_decide
theorem apart : ∀ x : Code, ∀ t ∈ goal, (hits x).length = 2 → (hits (x ^^^ t)).length ≠ 2 := by
  native_decide

theorem codeXor (x y : Mask) : code (x ^^^ y) = code x ^^^ code y := by
  simp only [code,nibXor];bv_decide

theorem pairMem (x y : Code) (m : x ^^^ y ∈ goal) : x ^^^ y ∈ pair x y := by
  have h := apart x _ m
  rw [show x ^^^ (x ^^^ y) = y by bv_decide] at h
  rw [pair,if_neg (fun a => h a.1 a.2)]
  simp

theorem pairSize (x y : Code) : (pair x y).length ≤ 1 ∧
    ((hits x).length = 2 → (hits y).length = 2 → (pair x y).length = 0) := by
  unfold pair; split <;> simp_all

theorem hitSeries {x t : Code} {L : List Code} (e : x ∈ L) (n : x ≠ 0) (u : t ∈ goal)
    (q : available (x ^^^ t)) : t ∈ series L := by
  have d : t ∈ hits x := List.mem_filter.mpr ⟨u,Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr n,q⟩⟩
  match L with
  | [] => simp at e
  | [a] => simp at e;subst x;exact d
  | [a,b] => simp at e; simp only [series,List.mem_append];rcases e with rfl|rfl <;> grind only
  | [a,b,c] => simp at e; simp only [series,List.mem_append];rcases e with rfl|rfl|rfl <;> grind only
  | a::b::c::d::r => exact u

theorem pairSeries {x y : Code} {L : List Code} (e : x ∈ L) (f : y ∈ L)
    (u : x ^^^ y ∈ goal) : x ^^^ y ∈ series L := by
  have q : x ≠ y := by
    intro a;rw [a,show y ^^^ y = 0 by bv_decide] at u;exact (show (0 : Code) ∉ goal by decide) u
  have d := pairMem x y u
  have r : x ^^^ y ∈ pair y x := by rw [show x ^^^ y = y ^^^ x by bv_decide];apply pairMem; rwa [show y ^^^ x = x ^^^ y by bv_decide]
  match L with
  | [] => simp at e
  | [a] => simp at e f;exact (q (e.trans f.symm)).elim
  | [a,b] => simp at e f; simp only [series,List.mem_append];rcases e with rfl|rfl <;> rcases f with f|f <;> subst y <;> grind only
  | [a,b,c] => simp at e f; simp only [series,List.mem_append];rcases e with rfl|rfl|rfl <;> rcases f with f|f|f <;> subst y <;> grind only
  | a::b::c::d::r => exact u

theorem bound (L : List Code) :
    (series L).length ≤ 2*L.length + (if L.length ≥ 2 then 1 else 0) := by
  match L with
  | [] => simp [series]
  | [x] => simpa [series] using two x
  | [x,y] =>
    have := two x;have := two y;have := pairSize x y
    simp only [series,List.length_append,List.length_cons,List.length_nil]
    omega
  | [x,y,z] =>
    have := two x;have := two y;have := two z
    have := pairSize x y;have := pairSize x z;have := pairSize y z
    simp only [series,List.length_append,List.length_cons,List.length_nil]
    change _ ≤ 7
    omega
  | a::b::c::d::r => simp only [series,goal,List.length_cons,List.length_nil];omega
