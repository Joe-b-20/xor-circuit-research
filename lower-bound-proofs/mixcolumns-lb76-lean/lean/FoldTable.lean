import ReplayResult
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}

def keys : List Nib := [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15]
def atoms4 : List Nib := [0,1,2,4,8]
def member (D : BitVec 16) (u : Nib) := D.getLsbD u.toNat
def book (F : List Gate) (t : Nat) : BitVec 16 :=
  BitVec.ofBoolListLE (keys.map fun u => (0::stage F).contains (Replay.spread t u))

theorem index (F : List Gate) (t : Nat) (u : Nib) :
    member (book F t) u ↔ Replay.spread t u ∈ (0:Mask)::stage F := by
  have h : ∀ u : Nib, u ∈ keys := by decide
  have law (b : Nib → Bool) (x : Nib) (m : x ∈ keys) :
      member (BitVec.ofBoolListLE (keys.map b)) x = b x := by
    simp only [keys,List.mem_cons,List.not_mem_nil,or_false] at m
    unfold member;rw [BitVec.getLsbD_ofBoolListLE]
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  rw [book,law _ _ (h u),List.contains_iff_mem]

def dot (f u : Nib) : Bool :=
  let a := f &&& u
  a.getLsbD 0 ^^ a.getLsbD 1 ^^ a.getLsbD 2 ^^ a.getLsbD 3

def extra (D : BitVec 16) (u f : Nib) :=
  keys.filter fun v => member D v && dot f v && !member D (v ^^^ u)

def side (f : Nib) := (([3,6,9,12] : List Nib).filter (dot f)).length
def diag (f : Nib) := (([7,11,13,14] : List Nib).filter (dot f)).length
def damage (last : Bool) (f : Nib) :=
  if last then 4 * side f else side f + diag f
def limitCost (last : Bool) (u : Nib) :=
  if last then (if dot 15 u then 7 else 10) else (if atoms4.contains u then 6 else 7)

theorem catalogue :
    ∀ D : BitVec 16, atoms4.all (member D) → ∀ u : Nib, member D u → u ≠ 0 →
    ∀ b : Bool, ∃ f : Nib, dot f u ∧
      (extra D u f).length + damage b f ≤ limitCost b u := by native_decide

theorem fixes (t : Nat) (s : t ∈ positions) (F : List Gate) (p : Valid F) :
    atoms4.all (member (book F t)) := by
  have v : ∀ t ∈ positions, ∀ u ∈ atoms4,
      Replay.spread t u ∈ (0:Mask)::inputs := by native_decide
  apply List.all_eq_true.mpr
  intro u m;rw [index]
  exact List.mem_cons.mpr ((List.mem_cons.mp (v _ s _ m)).imp_right fun y => (stageInfo p.fr).1 y)

theorem spreadXor : ∀ t ∈ positions, ∀ u v : Nib,
    Replay.spread t (u ^^^ v) = Replay.spread t u ^^^ Replay.spread t v := by native_decide

theorem dotAdd (f : Nib) (t : Nat) : Linear (fun x => dot f (nib t x)) := by
  constructor
  · simp [nib,dot]
  intro x y;rw [nibXor];unfold dot;bv_decide

def priceAt (t : Nat) (f : Nib) (i : Nat) :=
  if t = 7 ∧ i = 7 then 0 else ((primary (col i)).filter (fun x => dot f (nib t x))).length

theorem damageCount : ∀ t ∈ positions, ∀ f : Nib,
    (positions.map (priceAt t f)).sum = damage (t == 7) f := by native_decide

end
end MC.Cut.Strip.Fold
