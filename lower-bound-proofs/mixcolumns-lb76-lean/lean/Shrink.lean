import PairTable
namespace MC.PairRank
open MC.Short MC.Sharing MC.Mark MC.Innovations
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
attribute [local irreducible] MC.Innovations.lab MC.Mark.unary MC.Short.oddMask MC.Mark.tagged MC.Mark.make index

theorem sumsZero {f : Test} (ad : Additive f) {xs : Word} (z : Zero f xs) : Zero f (sums xs) := by
  induction xs with
  | nil => simp [Short.Zero,sums];exact addZero ad
  | cons a as ih =>
    have Q := ih (fun _ h => z _ (List.mem_cons_of_mem _ h))
    intro x m
    rw [sums] at m
    rcases List.mem_append.mp m with h|h
    · exact Q _ h
    obtain ⟨v,p,rfl⟩ := List.mem_map.mp h
    rw [ad,z _ List.mem_cons_self,Q v p];rfl

theorem shrinkOK {f : Test} (ad : Additive f) {xs : Word}
    (z : Zero f (shrink xs)) : Zero f xs := by
  induction xs with
  | nil => exact z
  | cons a as ih =>
    rw [shrink] at z
    have h : Zero f (shrink as) ∧ f a = false := by
      split at z
      · rename_i m
        exact ⟨z,sumsZero ad z _ (List.contains_iff_mem.mp m)⟩
      exact ⟨fun _ p => z _ (List.mem_cons_of_mem _ p),z _ List.mem_cons_self⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|i
    · exact h.2
    exact ih h.1 _ i

theorem diffLen (xs : Word) : (differences xs).length = xs.length - 1 := by
  simp [differences]
theorem monoLen (xs : Word) : (shrink xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    rw [shrink,List.length_cons];split <;> (try rw [List.length_cons]) <;> omega

def slot (x : Mask) := base (unary false x)
def edge (x y : Mask) := x ^^^ y ∈ pairs (core false)
def Label (x : Mask) := lab false x
def testEdge (f : Test) (x y : Mask) := f (slot x ^^^ slot y ^^^ Label (x ^^^ y)) = false
def across (f : Test) (x y : Mask) := edge x y → testEdge f x y
def One (f : Test) (x : Mask) := ∀ z ∈ unary false x, f (slot x) = f z

theorem oneOf {f : Test} (ad : Additive f) {x : Mask}
    (z : Zero f (differences (unary false x))) : One f x := by
  intro y m
  unfold slot
  generalize unary false x = L at *
  cases L with
  | nil => simp at m
  | cons a as =>
    rcases List.mem_cons.mp m with rfl|h
    · rfl
    have p := z _ (List.mem_map.mpr ⟨y,h,rfl⟩)
    rw [ad] at p
    exact Bool.xor_left_inj.mp (p.trans (Bool.xor_self _).symm)

theorem fixed {x : Mask} (m : x ∈ pairs (core false)) :
    (index (tagged false))[x]? = some (Label x) := by
  have k := MC.PairRank.table
  simp only [shared,Bool.and_eq_true] at k
  exact beq_iff_eq.mp (List.all_eq_true.mp k.1 _ (listed false m))

theorem heavy {x y : Mask} (h : 2 < (unary false x).length)
    (l : 1 < (unary false y).length) (k : 6 ≤ (unary false x).length + (unary false y).length) :
    acceptable (unary false x) (unary false y) (index (tagged false))[x ^^^ y]? = true := by
  have test := MC.PairRank.table
  simp only [shared,Bool.and_eq_true,List.all_eq_true] at test
  let M := make (tagged false)
  let A := M[x]?.getD []
  let B := M[y]?.getD []
  have get (v : Mask) : unary false v = (M[v]?.getD []).take 4 := by
    rw [unary]; rfl
  rw [get x] at h k ⊢
  rw [get y] at l k ⊢
  rw [List.length_take] at h l
  rw [List.length_take,List.length_take] at k
  have present (v : Mask) (p : 0 < (M[v]?.getD []).length) :
      (v,M[v]?.getD []) ∈ M.toList := by
    rw [Std.HashMap.mem_toList_iff_getElem?_eq_some]
    cases e : M[v]? with
    | none => simp [e] at p
    | some u => rfl
  have r := test.2 (x,A) (List.mem_filter.mpr ⟨present x (by omega),decide_eq_true (by change 2 < A.length;unfold A;omega)⟩)
    (y,B) (List.mem_filter.mpr ⟨present y (by omega),decide_eq_true (by change 1 < B.length;unfold B;omega)⟩)
  exact (Bool.or_eq_true_iff.mp r).resolve_left (by
    simp only [decide_eq_true_eq]; change ¬ A.length + B.length < 6;unfold A B;omega)
end MC.PairRank
