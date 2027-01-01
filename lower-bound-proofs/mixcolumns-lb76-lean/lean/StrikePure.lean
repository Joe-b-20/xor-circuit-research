import StrikeBasis
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Strike
open MC.Innovations (sums)
variable {V : Mask → Prop} {f : Mask → Mask} {D W I : Word}
open Spill
variable {a b c : Gate} {M : Mask}

def purePorts (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  distinctNew [] ((free F B).filter fun y => decide (port F B y ∧ y &&& M = 0))

theorem pureMem :
    y ∈ purePorts F B M ↔ port F B y ∧ y &&& M = 0 := by
  rw [purePorts,(newSpec _ _).2.1]
  constructor
  · intro h;exact of_decide_eq_true (List.mem_filter.mp h.1).2
  intro h;exact ⟨List.mem_filter.mpr ⟨h.1.1,decide_eq_true h⟩,by simp⟩

def slots (G : List Gate) (M : Mask) :=
  (G.flatMap (fun g => [g.1,g.2])).filter fun y => decide (y &&& M = 0)
def dark (G : List Gate) (M : Mask) :=
  G.filter fun g => decide (val g &&& M = 0)

theorem slotBound (F G : List Gate) (M : Mask) :
    (slots G M).length ≤ (G.filter (fun g => !Core.live F M g)).length + (dark G M).length := by
  induction G with
  | nil => simp [slots]
  | cons g G ih =>
    have a : g.1 &&& M = 0 → ¬Core.live F M g :=
      fun k u => (of_decide_eq_true u).1 k
    have b : g.2 &&& M = 0 → ¬Core.live F M g :=
      fun k u => (of_decide_eq_true u).2.1 k
    have e : g.1 &&& M = 0 → g.2 &&& M = 0 → val g &&& M = 0 := by
      unfold val;bv_decide
    unfold slots dark at *
    simp only [List.flatMap_cons,List.cons_append,List.nil_append,List.filter_cons,decide_eq_true_eq,
      Bool.not_eq_true'] 
    grind only [List.length_cons]

/-- Free ports killed by a projection must be paid by erased gates. Two
    killed operands at a gate also create a killed output with a later reader. -/
theorem pureBudget (p : Least F) (w : Window B M) :
    (purePorts F B M).length ≤ (erased F B M).length := by
  let K := dark (remnant F B) M
  have sub : K ⊆ remnant F B := fun _ m => (List.mem_filter.mp m).1
  have sel : K ⊆ F := fun _ m => (List.mem_filter.mp (sub m)).1
  have nd : (K.map val).Nodup :=
    injMapND (((gatesND p.valid.fr).filter _).filter _)
      (fun _ u _ v e => sameGate p.valid.fr (sel v) (sel u) e)
  have freeN (g) (j : g ∈ K) : val g ∉ free F B :=
    (rigid ⟨p.valid.ok,p.shortest⟩ B id (fun _ u => u.1)
      (fun _ _ => rfl) (fun _ _ => rfl) g (sub j)).2.2
  have n : ((K.map val) ++ purePorts F B M).Nodup := by
    refine List.pairwise_append.mpr ⟨nd,(newSpec _ _).1,?_⟩
    intro x t y q e
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp t
    exact freeN g m (e.symm ▸ (pureMem.mp q).1.1)
  have got {x : Mask} (g) (d : g ∈ remnant F B) (z : x &&& M = 0)
      (h : x = g.1 ∨ x = g.2) : x ∈ slots (remnant F B) M :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨g,d,by simpa using h⟩,decide_eq_true z⟩
  have c : ((K.map val) ++ purePorts F B M).length ≤ (slots (remnant F B) M).length := by
    apply subLen n
    intro x u
    rcases List.mem_append.mp u with i|i
    · obtain ⟨g,m,rfl⟩ := List.mem_map.mp i
      obtain ⟨j,t,k,y,e,r⟩ := remnantReaches p (sub m)
      have z : val g &&& M = 0 := of_decide_eq_true (List.mem_filter.mp m).2
      have ne : val g ≠ y := by
        intro a
        have o := w.outputs _ ⟨j,t,k,e⟩
        exact freeN _ m (by rw [a,←o,←a,z];simp [free])
      obtain ⟨h,v,d,_⟩ := Lens.childPath r ne
      exact got h (childRemnant p.valid (sub m) v d) z d
    obtain ⟨⟨_,g,m,t⟩,z⟩ := pureMem.mp i
    exact got g m z t
  rw [List.length_append,List.length_map] at c
  have b : (slots (remnant F B) M).length ≤ (erased F B M).length + K.length :=
    slotBound F _ M
  omega

end Strike
end
end MC.Cut.Strip.Fold.Triad.Core
