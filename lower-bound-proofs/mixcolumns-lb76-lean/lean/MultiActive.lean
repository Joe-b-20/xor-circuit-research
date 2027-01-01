import MultiJoin
import BeltCore
import IslandBounds

namespace MC.Cut.Strip.Fold.Triad.Multi
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 2900000
set_option maxRecDepth 16000
variable {F : List Gate} {x y : Mask} {g : Gate} {i : Nat}
abbrev B := BitVec 8

def byte (i : Nat) (x : Mask) : B := nib ((i+1)%8) x ++ nib i x

def both (i : Nat) (g : Gate) : Bool :=
  decide (g.1 &&& belt i ≠ 0) && decide (g.2 &&& belt i ≠ 0) && decide (val g &&& belt i ≠ 0)

theorem byteXor (i : Nat) (x y : Mask) : byte i (x ^^^ y) = byte i x ^^^ byte i y := by
  unfold byte
  rw [nibXor,nibXor,BitVec.xor_append]

theorem byteVal (i : Nat) (g : Gate) : byte i (val g) = byte i g.1 ^^^ byte i g.2 :=
  byteXor _ _ _

theorem byteZero (s : i ∈ positions) (x : Mask) : byte i x = 0 ↔ x &&& belt i = 0 := by
  have h := List.mem_range.mp s
  have t : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  unfold byte nib belt stripe
  rcases t with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_decide

theorem bothIff (s : i ∈ positions) (g : Gate) : both i g = true ↔
    byte i g.1 ≠ 0 ∧ byte i g.2 ≠ 0 ∧ byte i (val g) ≠ 0 := by
  simp only [both,Bool.and_eq_true,decide_eq_true_eq,Ne,byteZero s,and_assoc]

def basis : List B := [0,1,2,4,8,16,32,64,128]

def wrap : List B := [227,51,3,14,214,102,6,13,188,204,12,11,121,153,9,7]
def goals (i : Nat) := if i = 7 then wrap else MC.Belt.targets
private theorem info : ∀ i ∈ positions, inputs.map (byte i) ⊆ basis ∧
    goals i ⊆ outputs.map (byte i) ∧ (goals i).Nodup ∧ (∀ t ∈ goals i, t ∉ basis) := by
  native_decide

/-- Filtering away gates with a zero projected operand preserves the computation
of every nonzero projected output, including paths with cancellations. -/
theorem projected (p : Computes F) (s : i ∈ positions) (P : B → Prop)
    (base : ∀ t ∈ basis, P t)
    (step : ∀ g ∈ F.filter (both i), P (byte i g.1) → P (byte i g.2) → P (byte i (val g))) :
    ∀ t ∈ goals i, P t := by
  intro t mt
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp ((info i s).2.1 mt)
  apply ancestors (P := fun y => P (byte i y)) p.1 _ _ (p.2 _ m)
  · intro y my _
    exact base _ ((info i s).1 (List.mem_map.mpr ⟨y,my,rfl⟩))
  · intro g mg left right
    by_cases z : byte i (val g) = 0
    · rw [z]; exact base _ (by decide)
    by_cases a : byte i g.1 = 0
    · rw [byteVal,a]; simpa using right
    by_cases b : byte i g.2 = 0
    · rw [byteVal,b]; simpa using left
    exact step g (List.mem_filter.mpr ⟨mg,(bothIff s g).mpr ⟨a,b,z⟩⟩) left right

def moves (F : List Gate) (i : Nat) := (F.filter (both i)).map (fun g => byte i (val g))
def helpers (F : List Gate) (i : Nat) :=
  (moves F i).filter (fun v => decide (v ∉ goals i))

theorem reachable (p : Computes F) (s : i ∈ positions) (e : i ≠ 7) :
    ∀ t ∈ MC.Belt.targets, MC.Belt.Reach (helpers F i) t := by
  have eq : goals i = MC.Belt.targets := if_neg e
  rw [←eq]
  apply projected p s (MC.Belt.Reach (helpers F i))
  · exact fun _ m => .base m
  intro g m a b
  rw [byteVal]
  apply MC.Belt.Reach.step a b
  rw [←byteVal,←eq]
  by_cases w : byte i (val g) ∈ goals i
  · exact .inl w
  · exact .inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,m,rfl⟩,decide_eq_true w⟩)

def split (L : List B) (t : B) := ∃ a ∈ L, ∃ b ∈ L, a ^^^ b = t ∧ a ≠ 0 ∧ b ≠ 0

theorem wrapPossible (p : Computes F) :
    ∀ t ∈ wrap, split (basis ++ wrap ++ helpers F 7) t := by
  have s : 7 ∈ positions := by decide
  let L := basis ++ wrap ++ helpers F 7
  have h := projected p s (fun t => t ∈ L ∧ (t ∈ basis ∨ split L t))
    (by intro t m;exact ⟨List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m))),.inl m⟩)
    (by
      intro g m a b
      obtain ⟨l,r,_⟩ := (bothIff s g).mp (List.mem_filter.mp m).2
      refine ⟨?_,.inr ⟨_,a.1,_,b.1,(byteVal _ _).symm,l,r⟩⟩
      apply List.mem_append.mpr
      by_cases q : byte 7 (val g) ∈ goals 7
      · exact .inl (List.mem_append.mpr (.inr q))
      exact .inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,m,rfl⟩,decide_eq_true q⟩))
  exact fun t u => (h t u).2.resolve_left ((info _ s).2.2.2 t u)

private theorem splitCount (L : List B) (i : Nat) :
    (L.filter (fun v => decide (v ∈ goals i))).length +
    (L.filter (fun v => decide (v ∉ goals i))).length = L.length := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    by_cases m : v ∈ goals i <;> simp [m] at ih ⊢ <;> omega

theorem count (p : Computes F) (s : i ∈ positions) :
    (goals i).length + (helpers F i).length ≤ (F.filter (both i)).length := by
  obtain ⟨_,_,nd,disj⟩ := info i s
  have h := projected p s (fun t => t ∈ basis ∨ t ∈ moves F i)
    (fun _ m => .inl m) (fun g m _ _ => .inr (List.mem_map.mpr ⟨g,m,rfl⟩))
  have incl : goals i ⊆ (moves F i).filter (fun v => decide (v ∈ goals i)) := by
    intro t mt
    exact List.mem_filter.mpr ⟨(h t mt).resolve_left (disj t mt),decide_eq_true mt⟩
  have lb := subLen nd (fun _ m => incl m)
  have eq := splitCount (moves F i) i
  have eq' : (moves F i).length = (F.filter (both i)).length := List.length_map _
  unfold helpers
  omega

end MC.Cut.Strip.Fold.Triad.Multi
