import Bipolar
import FreeReach
import Contact

namespace MC.Side
open MC.Bipolar
set_option maxHeartbeats 165000
namespace OneCost
variable {h x y : Val} {D : List Val}

/-- Identify each value with its translate by the unique pure helper. -/
def canon (h x : Val) : Val := if x ≤ x ^^^ h then x else x ^^^ h

theorem shift (h x : Val) : canon h (x ^^^ h) = canon h x := by
  unfold canon
  bv_decide

def required (h : Val) :=
  (distinctKeys (canon h) targets).filter fun u => !(base.map (canon h)).contains u

theorem six : ∀ h : Val, 6 ≤ (required h).length := by native_decide

theorem independent : ∀ x ∈ base ++ targets, ∀ y ∈ base ++ targets,
    x ^^^ y ∈ targets → x = 0 ∨ y = 0 := by native_decide

theorem mapped (m : D ⊆ targets) (a : ReachWith [h] ([h] ++ D) x) :
    (x ∈ base ++ targets ∨ x = h) ∧ canon h x ∈ (base ++ D).map (canon h) := by
  have zh : canon h 0 = canon h h := by simpa using (shift h 0).symm
  have helper : canon h h ∈ (base ++ D).map (canon h) :=
    List.mem_map.mpr ⟨0,List.mem_append.mpr (.inl List.mem_cons_self),zh⟩
  induction a with
  | @base x b =>
    exact ⟨.inl (List.mem_append.mpr (.inl b)),List.mem_map_of_mem (List.mem_append.mpr (.inl b))⟩
  | @seed x s =>
    rcases List.mem_append.mp s with a|a
    · have t := List.mem_singleton.mp a
      exact ⟨.inr t,t.symm ▸ helper⟩
    exact ⟨.inl (List.mem_append.mpr (.inr (m a))),List.mem_map_of_mem (List.mem_append.mpr (.inr a))⟩
  | @step x y _ _ t i j =>
    rcases t with u|u
    · refine ⟨.inl (List.mem_append.mpr (.inr u)),?_⟩
      rcases i.1 with v|rfl
      · rcases j.1 with z|rfl
        · rcases independent x v y z u with rfl|rfl
          · simpa using j.2
          · simpa using i.2
        rw [shift]
        exact i.2
      rw [BitVec.xor_comm,shift]
      exact j.2
    have e := List.mem_singleton.mp u
    exact ⟨.inr e,by rw [e];exact helper⟩
end OneCost

open OneCost
theorem singleCost {H D : List Val} (n : H.length = 1) (s : D ⊆ targets)
    (w : ∀ t ∈ targets, ReachWith H (H ++ D) t) : 6 ≤ D.length := by
  obtain ⟨h,rfl⟩ := List.length_eq_one_iff.mp n
  have m : required h ⊆ D.map (canon h) := by
    intro x a
    obtain ⟨u,v⟩ := List.mem_filter.mp a
    obtain ⟨y,t,rfl⟩ := (spec _ _ _).mp u
    have q := (mapped s (w y t)).2
    rw [List.map_append] at q
    exact (List.mem_append.mp q).resolve_left fun i => by rw [List.contains_iff_mem.mpr i] at v;exact Bool.false_ne_true v
  have q := MC.Reverse.subLen (xs:=required h) (ys:=D.map (canon h))
    ((nodup _ _).filter _) (fun _ a => m a)
  rw [List.length_map] at q
  exact Nat.le_trans (six h) q
end MC.Side
