import QuietQuotient
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
open MC.Innovations (sums)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}
namespace Quotient

def evenLow (F : List Gate) := ∀ t ∈ Exterior.boundary F, t &&& 4 = 0
def lowRows := primary (col 2)
def seeds := 0 :: inputs.map lo

def adjust (x : Mask) := (seeds.filter fun z => (sums lowRows).contains (x ^^^ z)).headD 0
def label (x : Mask) := x ^^^ adjust x

private theorem root (m : x ∈ seeds) : label x = 0 :=
  beq_iff_eq.mp (List.all_eq_true.mp (show seeds.all fun z => label z == 0 by native_decide) x m)

private theorem row (m : x ∈ lowRows) : lo x = x ∧ label x = x ∧ (tag x &&& 4 = 4) :=
  of_decide_eq_true (List.all_eq_true.mp (show lowRows.all fun z =>
      decide (lo z = z ∧ label z = z ∧ tag z &&& 4 = 4) by native_decide) x m)

private theorem keyStep (m : lo (x ^^^ y) ∈ lowRows) :
    label (lo (x ^^^ y)) = label (lo x) ^^^ label (lo y) := by
  have v := gen m
  have h : lo (x ^^^ y) = lo x ^^^ lo y := by unfold lo;bv_decide
  have a : adjust (lo x) = adjust (lo y) := by
    unfold adjust
    congr 1
    apply List.filter_congr
    intro z _
    apply Bool.eq_iff_iff.mpr
    simp only [List.contains_iff_mem]
    constructor
    · intro k
      rw [show lo y ^^^ z = lo (x ^^^ y) ^^^ (lo x ^^^ z) by bv_decide]
      exact Innovations.add v k
    · intro k
      rw [show lo x ^^^ z = lo (x ^^^ y) ^^^ (lo y ^^^ z) by bv_decide]
      exact Innovations.add v k
  rw [(row m).2.1,h,label,label,a]
  bv_decide

private theorem inputLow (m : x ∈ localRows) : lo x ∈ lows := by
  exact List.contains_iff_mem.mp (List.all_eq_true.mp
    (show localRows.all (fun z => lows.contains (lo z)) by native_decide) x m)

private theorem haveKey (m : g ∈ F) (q : Triple.quiet (val g)) (n : lo (val g) ∉ lows) :
    lo (val g) ∈ keys F := by
  have h : val g ∉ localRows := fun u => n (inputLow u)
  apply ((Core.newSpec _ _).2.1 _).mpr
  exact ⟨List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,by simp [aux,q,h]⟩,rfl⟩,n⟩

private theorem splitLow (x : Mask) (m : x ∈ lows) : x ∈ seeds ∨ x ∈ lowRows :=
  of_decide_eq_true (List.all_eq_true.mp
    (show lows.all (fun z => decide (z ∈ seeds ∨ z ∈ lowRows)) by native_decide) x m)

private theorem generated (p : Valid F) (e : evenLow F) (m : x ∈ lowRows) :
    x ∈ sums ((keys F).map label) := by
  have k := p.ok.2 x ((show lowRows ⊆ outputs by native_decide) m)
  have q := List.all_eq_true.mp (show lowRows.all Triple.quiet by native_decide) _ m
  suffices label (lo x) ∈ sums ((keys F).map label) by rwa [(row m).1,(row m).2.1] at this
  apply ancestors (P := fun z => Triple.quiet z → label (lo z) ∈ sums ((keys F).map label))
    p.ok.1 _ _ k q
  · intro y a _ _
    rw [root (List.mem_cons_of_mem _ (List.mem_map_of_mem a))]
    exact Innovations.zero _
  intro g t a b s
  by_cases n : lo (val g) ∈ lows
  · rcases splitLow _ n with u|u
    · rw [root u];exact Innovations.zero _
    have v : Triple.quiet g.1 ∧ Triple.quiet g.2 := by
      apply Classical.byContradiction;intro bad
      have d := e _ (Exterior.touch p.ok t (by grind))
      have c := (row u).2.2
      unfold lo TwoHoles.in12 tag stripe Mask at *
      bv_decide
    rw [val,keyStep u]
    exact Innovations.add (a v.1) (b v.2)
  exact gen (List.mem_map_of_mem (haveKey t s n))

/-- If no odd low parity enters the boundary, the quiet part must
supply at least four distinct low projections besides outputs and units.
This includes the case of arbitrary mixing with stripes 4, 5 and 6. -/
theorem fourKeys (p : Valid F) (e : evenLow F) : 4 ≤ (keys F).length := by
  have a := Innovations.included (L:=lowRows) (fun _ h => generated p e h)
  have k := MC.Sharing.length_le (show (sums lowRows).Nodup by native_decide) (fun _ x => a x)
  rw [Innovations.sumsize,Innovations.sumsize,List.length_map] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

theorem twentyThree (p : Valid F) (e : evenLow F) :
    23 + Exterior.visible F + (F.filter (spare F [])).length ≤
      F.length + (Exterior.captured F shortRows).length := by
  have := sevenPrice p
  have := fourKeys p e
  omega
end Quotient
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
