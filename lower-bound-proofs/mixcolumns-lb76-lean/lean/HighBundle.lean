import PathConflict
import TightColumns
import ExcludeTails
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical TwoHoles
open Triple (quiet)
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate}

def charge12 (F : List Gate) := Joint.paid F 1 + Joint.paid F 2 + (if Joint.paid F 4 = 0 then 0 else 1)

theorem topPaths (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (w : 2 ≤ charge12 F) :
    ∃ L U, (∀ a ∈ L, a.2 ∈ wires F ∧ quiet a.2 ∧ a.2 ∉ primary (col 2)) ∧
      (Innovations.sums (L.map Prod.snd)).Nodup ∧
      subsum L 1 = row 2 ∧ subsum L 2 = row 10 ∧ subsum L 4 = row 18 ∧
      subsum L 8 = row 26 ∧ U.length ≤ 5 ∧ known L U := by
  obtain ⟨_,_,h,t,e,n,u,_⟩ := tightAny p l s w
  exact pathsAt15 p e n (Exterior.unique p (by omega) (by omega) (by omega))

theorem prohibit (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (w : 2 ≤ charge12 F) (x : Joint.paid F 1 ≤ 1) (y : Joint.paid F 2 ≤ 1) : False := by
  obtain ⟨L,U,a,h,b,c,d,e,len,u⟩ := topPaths p l s w
  have cl := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have z := (tightAny p l s w).1
  have g := actualReads b c d e
  have v := onlyOneMiss p cl z (t:=1) (by decide) x h g u a
  have t := onlyOneMiss p cl z (t:=2) (by decide) y h g u a
  have := countSigns v t
  omega

theorem bundle90 (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (Q : Bundle.Plan) (e : Q.root = F) (v : Bundle.Valid Q) : 90 ≤ Bundle.totalCost Q := by
  apply Nat.le_of_not_gt;intro q
  have cl := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have k := (rankRise p cl l).2.1
  unfold TwoHoles.bank Joint.paid at k
  simp only [List.length_map,List.length_append] at k
  obtain ⟨a,b,c,_⟩ := Bundle.Stage.paidBoundary v (by omega) (by rw [e];unfold Joint.paid;omega)
  rw [e] at a b c
  exact prohibit p l s (Nat.le_of_eq a.symm) b c

/-- No 76-gate program can satisfy these three-block conditions while
reaching a bundle of cost 89. Larger routed costs are allowed. -/
theorem arbitraryBundle (ok : Computes F) (l : F.length ≤ 76)
    (s : affected F ⊆ [0,2,3]) :
    ∀ Q : Bundle.Plan, Q.root = F → Bundle.Valid Q → 90 ≤ Bundle.totalCost Q :=
  bundle90 (Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩) l s
end
end MC.Cut.Strip.Fold.Triad.Exterior
