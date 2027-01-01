import GateExit
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
variable {F : List Gate} {g : Gate} {x y : Mask} {W : Word}

def localRows : Word := primary (col 2) ++ primary (col 5) ++ primary (col 6)
def shortRows : Word := primary (col 5) ++ primary (col 6)
def captured (F : List Gate) (R : Word) := R.filter fun x => (boundary F).contains (tag x)

/-- Minimal number of independent signatures needed to cover n quiet rows. -/
def cost (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 4 then 1 else if n ≤ 5 then 2 else if n ≤ 6 then 3
  else if n ≤ 8 then 4 else if n ≤ 10 then 5 else 6

def shortCost (n : Nat) : Nat :=
  if n = 0 then 0 else if n ≤ 1 then 1 else if n ≤ 2 then 2 else if n ≤ 4 then 3
  else if n ≤ 6 then 4 else 5

private def closeSet : Word → Word
  | [] => [0]
  | a :: as =>
    let S := closeSet as
    if S.contains a then S else S ++ S.map (a ^^^ ·)

private theorem closeSub (s : W ⊆ boundary F) : closeSet W ⊆ boundary F := by
  induction W with
  | nil =>
    intro x m
    rw [List.mem_singleton.mp m]
    exact zero F
  | cons a as ih =>
    have h := ih (fun _ j => s (List.mem_cons_of_mem _ j))
    intro x m
    rw [closeSet] at m
    split at m
    · exact h m
    rcases List.mem_append.mp m with m|m
    · exact h m
    obtain ⟨b,u,rfl⟩ := List.mem_map.mp m
    exact plus (s List.mem_cons_self) (h u)

private def keys : Word :=
  [0x20202000,0x20200020,0x20002020,0x00202020,0x00002060,0x00202040,0x20200040,0x20000060]

private def tested (a : Bool) (L : Word) : Prop :=
  let all := if a then [4,4,4,4] ++ L else L
  let s := closeSet all
  s.Nodup ∧ 2 ^ cost all.length ≤ s.length ∧
    2 ^ (shortCost L.length + (if a then 1 else 0)) ≤ s.length

private instance (a : Bool) (L : Word) : Decidable (tested a L) := by
  unfold tested;infer_instance

private def put (b : Bool) (x : Mask) (L : Word) := if b then x :: L else L

private theorem check512 : ∀ a b c d e f g h i : Bool,
    tested a (put b 0x20202000 (put c 0x20200020 (put d 0x20002020 (put e 0x00202020
    (put f 0x00002060 (put g 0x00202040 (put h 0x20200040 (put i 0x20000060 [])))))))) := by
  native_decide

private theorem classified (z : Mask → Bool) :
    tested (z 4) (keys.filter z) := by
  simp only [keys,List.filter_cons,List.filter_nil]
  exact check512 (z 4) (z 0x20202000) (z 0x20200020) (z 0x20002020) (z 0x00202020)
    (z 0x00002060) (z 0x00202040) (z 0x20200040) (z 0x20000060)

theorem table (p : Computes F) :
    14 + cost (captured F localRows).length ≤ (F.filter incoming).length ∧
    14 + shortCost (captured F shortRows).length +
      (if (boundary F).contains 4 then 1 else 0) ≤ (F.filter incoming).length := by
  let z : Mask → Bool := fun x => (boundary F).contains x
  have h : (captured F localRows).map tag =
      if z 4 then [4,4,4,4] ++ keys.filter z else keys.filter z := by
    change List.map tag (localRows.filter (z ∘ tag)) = _
    rw [← List.filter_map,show localRows.map tag = [4,4,4,4] ++ keys by native_decide,List.filter_append]
    cases a : z 4 <;> simp only [List.filter_cons,List.filter_nil,a,Bool.false_eq_true,if_true,if_false,List.nil_append,List.cons_append]
  have h' : (captured F shortRows).map tag = keys.filter z := by
    change List.map tag (shortRows.filter (z ∘ tag)) = _
    rw [← List.filter_map,show shortRows.map tag = keys by native_decide]
  have s : (captured F localRows).map tag ⊆ boundary F := by
    intro y m
    obtain ⟨x,k,rfl⟩ := List.mem_map.mp m
    exact List.contains_iff_mem.mp (List.mem_filter.mp k).2
  obtain ⟨nd,l,r⟩ := classified z
  rw [h] at s
  have cap := capacity p (closeSub s) nd
  have a := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans l cap)
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (Nat.le_trans r cap)
  rw [← h,List.length_map] at a
  rw [← h',List.length_map] at b
  have := fourteen p
  unfold z at b
  omega
end MC.Cut.Strip.Fold.Triad.Exterior
