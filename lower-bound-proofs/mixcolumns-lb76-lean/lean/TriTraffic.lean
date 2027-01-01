import TriGeometry
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

variable {u v : Nat}

def splitUse (F : List Gate) (s : Nat) (ρ : Mask → Mask) (h : Mask) :=
  ∃ i ∈ positions, block i = s ∧ ∃ x ∈ wires F, x ∉ stage F ∧ usedAt F i x ∧ Across F x ∧
    seeAt i (ρ x) ≠ ρ x ∧ seeAt i (ρ x) = h

def physical (F : List Gate) (s : Nat) (D h : Mask) :=
  h ∉ (0 : Mask)::stage F ∧ ∃ g ∈ F, val g = h ^^^ D ∧ val g ∉ stage F ∧ Across F (val g) ∧
    ∃ i ∈ positions, block i = s ∧ usedAt F i (val g) ∧ seeAt i (val g) = h

theorem stripeImage (d : localTo t X) (a : t ∈ positions) (b : i ∈ positions)
    (k : localTo i x) (n : x ≠ 0) (e : X ≠ x) :
    localTo i (project t X f x) ∧ project t X f x ≠ 0 := by
  by_cases z : t = i
  · subst i;unfold project;split
    · unfold localTo at *;bv_decide
    exact ⟨k,n⟩
  rw [off (other a b z k)];exact ⟨k,n⟩

theorem DuoData.cross (d : DuoData F s t u v X Y Z)
    (kill : project t X f X = 0) (m : splitUse F s (project t X f) x) (nz : x ≠ 0) :
    options s u v ∧ localTo (shared s u v) x ∧
    ∃ y, project t X f y = x ∧
      (y ∉ (0:Mask)::stage F → physical F s (Y ^^^ Z) y) := by
  obtain ⟨i,a,k,z,w,n,h,c,r,rfl⟩ := m
  obtain ⟨j,b,e,g⟩ := (hasOther a k n h c).2.2
  have l := linearProj d.tp d.lx f
  have clear (q) (m : q ∈ arrivals F (block j)) : project t X f (Portals.signal F q) = 0 := by
    rw [d.others _ e _ m,kill]
  have j1 := l.fit d.ok clear b rfl w n g
  have r1 : Flow.rest i z = Y ^^^ Z := by
    apply (d.rest a k w n h).resolve_left
    intro y;apply r;rw [l.comm _ a];apply congrArg (project t X f);unfold Flow.rest at y;bv_decide
  have o := d.blind a r1
  have p1 := stripeImage (f:=f) d.lx d.tp d.up d.ly d.fy.1 d.xy
  have p2 := stripeImage (f:=f) d.lx d.tp d.vp d.lz d.fz.1 d.xz
  have visible : seeAt j (project t X f Y ^^^ project t X f Z) =
      project t X f Y ^^^ project t X f Z := by
    rw [←l.linear,←r1,Flow.rest,l.linear,← l.comm _ a]
    unfold seeAt at j1 ⊢;bv_decide
  have y := seePair b d.up d.vp p1.1 p2.1 p1.2 p2.2 d.diff visible
  have gap : Lens.window i &&& Lens.window j ≠ 0 := by
    unfold seeAt at nz j1;bv_decide
  have law := (crossing _ a _ b _ d.up _ d.vp d.diff o.1 o.2 y.1 y.2).2 gap
  rw [k] at law
  have hx : localTo (shared s u v) (seeAt i (project t X f z)) := by
    obtain ⟨_,m⟩ := law;unfold localTo at m ⊢;unfold seeAt at j1 ⊢;bv_decide
  refine ⟨law.1,hx,seeAt i z,(l.comm _ a _).symm,?_⟩
  intro no
  obtain ⟨g,m,eq⟩ := List.mem_map.mp ((List.mem_append.mp w).resolve_right fun h => n ((stageInfo d.ok.fr).1 h))
  exact ⟨no,g,m,by unfold Flow.rest at r1;bv_decide,eq.symm ▸ n,eq.symm ▸ c,
    i,a,k,eq.symm ▸ h,by rw [eq]⟩

end Triad
end
end MC.Cut.Strip.Fold
