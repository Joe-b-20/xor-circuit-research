import TightPlan
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Physical Exterior ShortCover
set_option maxHeartbeats 2400000
set_option maxRecDepth 15000
section
variable {F : List Gate}

/-- Counts in order are excess, incoming gates, local helpers on 2,
    mixed helpers, other short helpers, captured short rows and direct short rows. -/
abbrev Profile := Nat × Nat × Nat × Nat × Nat × Nat × Nat

def profile (F : List Gate) : Profile :=
  (over F, (F.filter Seventh.incoming).length, (F.filter pure2).length,
    (noisyCodes F).length, (plainCodes F).length, (Exterior.captured F shortRows).length,
    (direct F).length)

/-- Necessary conditions. No existence claim is made for any profile. -/
def profiles : List Profile := [
  (0,15,2,1,3,0,1),
  (0,15,2,1,4,0,0),
  (0,15,2,2,3,0,0),
  (0,15,3,0,4,0,0),
  (0,16,2,0,3,1,1),
  (0,16,2,0,4,0,0),
  (0,16,2,0,4,1,0),
  (0,16,2,1,3,1,0),
  (0,17,2,0,3,2,0),
  (0,18,2,0,2,4,0),
  (0,19,2,0,1,6,0),
  (0,20,2,0,0,8,0),
  (1,15,2,0,4,0,0)]

private theorem classify (o i a m r c d : Nat)
    (bill : o+i+a+m+r+d = 22)
    (aux : 18 ≤ o+i+a+m)
    (coverage : 8 ≤ c+d+m+2*r)
    (lo : 2 ≤ a) (hi : a+o ≤ 3)
    (low : 15 ≤ i) (high : i ≤ 20)
    (one : i = 15 → c = 0) (two : i = 16 → c ≤ 1)
    (many : 17 ≤ i → c+32 = 2*i) : (o,i,a,m,r,c,d) ∈ profiles := by
  have finite : ∀ o ∈ List.range 2, ∀ i ∈ [15,16,17,18,19,20], ∀ a ∈ [2,3],
      ∀ m ∈ List.range 3, ∀ r ∈ List.range 5, ∀ c ∈ List.range 9, ∀ d ∈ List.range 2,
      o+i+a+m+r+d = 22 → 18 ≤ o+i+a+m → 8 ≤ c+d+m+2*r → a+o ≤ 3 →
      (i = 15 → c = 0) → (i = 16 → c ≤ 1) → (17 ≤ i → c+32 = 2*i) →
      (o,i,a,m,r,c,d) ∈ profiles := by native_decide
  exact finite o (List.mem_range.mpr (by omega)) i (by simp;omega) a (by simp;omega)
    m (List.mem_range.mpr (by omega)) r (List.mem_range.mpr (by omega))
    c (List.mem_range.mpr (by omega)) d (List.mem_range.mpr (by omega))
    bill aux coverage hi one two many

theorem planProfiles (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    profile F ∈ profiles := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have t := tightPlan ok l s
  have j := noisyBudget p s t.boundary4
  have e := t.exactBill
  have c := t.charge
  have a := t.stage
  have b := t.len
  have n := countNoise F
  have v := visiblePartition F
  refine classify _ _ _ _ _ _ _ ?_ j (spanPressure p) t.pure.1 t.pure.2
    t.incoming.1 t.incoming.2 ?_ ?_ t.capture
  · omega
  all_goals
    have z := (Exterior.table p.ok).2
    rw [if_pos (List.contains_iff_mem.mpr t.boundary4)] at z
    unfold shortCost at z
    repeat' first | omega | split at z

theorem profileCount : profiles.Nodup ∧ profiles.length = 13 := by simp [profiles]
#print axioms planProfiles
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
