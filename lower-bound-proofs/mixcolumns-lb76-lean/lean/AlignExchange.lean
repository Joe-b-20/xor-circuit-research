import AlignView
import GateExchange
import DuoCount
import MixedExchange

namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Side.Optimal
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F L K : List Gate} {g h a : Gate} {i j : Nat} {f : Nib → Nib}
variable {H : List MC.Side.Val}

theorem View.freshTriangle (v : View F i j L K f H) (p : Valid F) (s : Triple.Pair i j)
    (m : g ∈ F) (x : nib j g.1 ≠ 0) (y : nib j g.2 ≠ 0) (z : nib j (val g) ≠ 0) :
    g ∈ K ∧ MC.Side.Optimal.Fresh H (tuned j i f (val g)) := by
  have d : ∀ u ∈ MC.Side.targets ++ H, u ∉ MC.Side.base := by
    intro u mu
    rcases List.mem_append.mp mu with q|q
    · exact targetNotBase _ q
    exact ((MC.Side.Optimal.clean v.opt).2.2 _ q).1
  refine ⟨?_,tunedFresh p s v.lin v.exc v.nd v.perm d m x y z⟩
  apply Classical.byContradiction
  intro n
  have active (r : Mask) (a : nib j r ≠ 0) : act r := by
    apply bne_iff_ne.mpr
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> unfold nib at a <;> unfold stripe <;> bv_decide
  have l : Triple.live g := by
    simp [Triple.live,Triple.feed,Triple.quiet,active _ x,active _ y,active _ z]
  exact (v.exc g m l z n).elim (fun u => x u.1) (fun u => y u.1)

theorem View.exchange (v : View F i j L K f H) (p : Valid F) (s : Triple.Pair i j)
    (sub : L ⊆ transfers F j) (ind : (nibSums (L.map (signal i j))).Nodup) (nd : L.Nodup)
    (cap : (activeList F j).length ≤ 13 + L.length) (u : a ∈ L) (m : g ∈ transfers F j)
    (r : nibChi (L.map (signal i j)) (signal i j a) (signal i j g)) :
    ∃ U, Opt U ∧ (∀ t ∈ MC.Side.targets, Common H U (low t)) ∧
      (label j a :: H.map low).Perm (label j g :: U.map low) := by
  obtain ⟨J,x,y,z,w⟩ := gateExchange sub ind nd u m r
  have eq := w.length_eq
  simp only [List.length_cons] at eq
  obtain ⟨R,q,U,d⟩ := viewOf p s x y z (by omega)
  exact ⟨U,d.opt,commonTuned p s v.lin.2 d.lin.2 v.closed d.closed,
    labelSwap v.factor d.factor v.perm d.perm w⟩

theorem View.apart (v : View F i j L K f H) (p : Valid F) (s : Triple.Pair i j)
    (sub : L ⊆ transfers F j) (ind : (nibSums (L.map (signal i j))).Nodup) (nd : L.Nodup)
    (cap : (activeList F j).length ≤ 13 + L.length) (u : a ∈ L)
    :
    ∀ g ∈ transfers F j, ∀ h ∈ transfers F j,
      nibChi (L.map (signal i j)) (signal i j a) (signal i j g) →
      nibChi (L.map (signal i j)) (signal i j a) (signal i j h) →
      ∀ z, ¬ Tri H (label j g) (label j h) z := by
  intro g m h n b c z
  obtain ⟨U,r,t,w⟩ := v.exchange p s sub ind nd cap u m b
  obtain ⟨V,q,f,k⟩ := v.exchange p s sub ind nd cap u n c
  exact MC.Side.Optimal.exchange v.opt r q t f w k

end
end MC.Cut.Strip.Fold.Triad.TwoGap
