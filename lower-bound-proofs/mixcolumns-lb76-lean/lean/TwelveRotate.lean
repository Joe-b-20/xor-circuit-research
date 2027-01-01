import TwelveOrder
namespace MC.Cut.Strip.Twelve
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 4000000
set_option maxRecDepth 19000
variable {F G : List Gate} {J : Word} {g : Gate} {x : Mask}
open Joint

def rotateByte (x : V) : V :=
  let a := ((x &&& 7) <<< 1) ||| ((x >>> 3) &&& 1)
  let b := (x.getLsbD 4 ^^ x.getLsbD 5 ^^ x.getLsbD 6)
  a ||| ((x &&& 48) <<< 1) ||| if b then 16 else 0
def roll : Nat → V → V
  | 0,x => x
  | n+1,x => rotateByte (roll n x)
def reps : List (List V) := [[25, 51, 85], [42, 51, 85], [51, 76, 85], [51, 85, 127], [25, 51, 102], [51, 102, 127], [42, 51, 76], [42, 51, 127]]
def fixed : List V := [62,109,75,23]

theorem rotateOrdered {L : List V} (w : Ordered L) (i : Nat) : Ordered (L.map (roll i)) := by
  induction i with
  | zero => simpa [show roll 0 = id by rfl] using w
  | succ i ih =>
    rw [show roll (i+1) = rotateByte ∘ roll i from rfl,← List.map_map]
    generalize L.map (roll i) = M at ih ⊢
    have inj : ∀ a b, rotateByte a = rotateByte b → a = b := by native_decide
    have xor : ∀ a b, rotateByte (a ^^^ b) = rotateByte a ^^^ rotateByte b := by native_decide
    have known (A : List V) (x : V) :
        Known (A.map rotateByte) (rotateByte x) ↔ Known A x := by
      have eq := (show ∀ x, free (rotateByte x) = free x by native_decide) x
      simp only [Known,eq,List.mem_map]
      exact or_congr Iff.rfl ⟨fun ⟨y,h,e⟩ => inj _ _ e ▸ h,fun h => ⟨x,h,rfl⟩⟩
    clear w
    induction ih with
    | nil => exact .nil
    | @cons L a b _ u v z h =>
      rw [List.map_cons,xor]
      exact .cons h ((known L a).mpr u) ((known L b).mpr v)
        (by rw [← xor,known]; exact z)

theorem notFree : ∀ D ∈ reps, (D ++ fixed).Nodup ∧ (D ++ fixed).length = 7 ∧
    (D ++ fixed).all (fun x => !free x) := by native_decide

theorem covers : (subsets both).all (fun Y => !spans Y || (List.range 4).any fun i =>
    reps.any fun D => (D ++ fixed).all (fun v =>
      (Y ++ goals).any fun x => roll i (pack x) == v)) := by native_decide

theorem rotateBasis (out : goals ⊆ J) (b : spans (diagIn J)) {L : List V}
    (h : ∀ x ∈ J, Known L (pack x)) : ∃ i, ∃ D ∈ reps, D ++ fixed ⊆ L.map (roll i) := by
  have e := List.all_eq_true.mp covers (diagIn J) (containsFilter _ _)
  rw [b,Bool.not_true,Bool.false_or] at e
  obtain ⟨i,r,u⟩ := List.any_eq_true.mp e
  obtain ⟨D,m,v⟩ := List.any_eq_true.mp u
  refine ⟨i,D,m,?_⟩
  intro y s
  obtain ⟨x,a,c⟩ := List.any_eq_true.mp (List.all_eq_true.mp v y s)
  have l : x ∈ J := (List.mem_append.mp a).elim
    (fun t => List.contains_iff_mem.mp (List.mem_filter.mp t).2) (fun t => out t)
  refine List.mem_map.mpr ⟨pack x,?_,beq_iff_eq.mp c⟩
  have q : ∀ i ∈ List.range 4, ∀ x, free (roll i x) = free x := by native_decide
  have z := List.all_eq_true.mp (notFree _ m).2.2 _ s
  rw [← beq_iff_eq.mp c,q _ r] at z
  exact (h x l).resolve_left (by simpa using z)
end MC.Cut.Strip.Twelve
