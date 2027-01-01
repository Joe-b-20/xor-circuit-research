import Zone86
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}


def bases : List Dict := [19, 35, 131, 1027, 21, 37, 133, 1029, 145, 1041, 161, 1057, 22, 38, 134, 1030, 50, 1042, 162, 1154, 52, 148, 1060, 1156, 176, 1072, 1168, 1184]
def feeds (d : Dict) := bases.any fun k => k ||| d == d
def penalty (d _r : Dict) := if feeds d then 1 else 0
theorem feedTest : certified penalty 4 nextBit = true := by native_decide

theorem feedsUp {l u : Dict} (e : l ||| u = u) (v : feeds l) : feeds u := by
  obtain ⟨k,m,t⟩ := List.any_eq_true.mp v
  exact List.any_eq_true.mpr ⟨k,m,beq_iff_eq.mpr
    (by have a := beq_iff_eq.mp t;rw [← e,←BitVec.or_assoc,a])⟩

theorem penaltyUp : Up penalty := by
  intro l r u v a _
  unfold penalty
  by_cases y : feeds l
  · rw [if_pos y,if_pos (feedsUp a y)];omega
  rw [if_neg y];omega

theorem feedNear : ∀ s : Dict, feeds s → L Kind.step s = 0 →
    L Kind.diag s = cost s → s ∈ Back.nearSet := by native_decide

def possible (a b c : Nib) := [0,a,b,c,a ^^^ b,a ^^^ c,b ^^^ c,a ^^^ b ^^^ c]
theorem tripleTest : ∀ a b c : Nib, 3 ∈ possible a b c → 6 ∈ possible a b c →
    12 ∈ possible a b c → feeds (flag a ||| flag b ||| flag c) := by native_decide
end MC.Cut.Strip.Zones
