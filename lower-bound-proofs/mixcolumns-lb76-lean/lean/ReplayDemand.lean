import ReplayGeneral
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical

/-- The smallest set of pairs needed after supplying I. Equal projected
values at the same original wire are identified across windows. -/
inductive Need (F : List Gate) (I : Word) : Mask → Mask → Prop
  | output {i : Nat} {x : Mask} (s : i ∈ positions) (m : x ∈ primary (col i)) : Need F I x x
  | parent {g : Gate} {i : Nat} {x : Mask} (m : g ∈ F) (u : i ∈ usesAt F g)
      (n : Need F I (val g) (seeAt i (val g)))
      (a : x = g.1 ∨ x = g.2) (v : seeAt i x ∉ I) :
      Need F I x (seeAt i x)

def prune (F : List Gate) (I : Word) : Selection :=
  fun x y => ¬Need F I x y

theorem canonical (F : List Gate) (I : Word) : Cut F (prune F I) I := by
  refine ⟨fun _ s _ m h => h (.output s m),?_⟩
  intro g m i u d x a b
  have h : Need F I (val g) (seeAt i (val g)) := Classical.byContradiction d
  exact Classical.byContradiction fun k => b (.parent m u h a k)

theorem least {D : Selection} (c : Cut F D I) (a : Need F I x y) : ¬D x y := by
  induction a with
  | output s m => exact c.fixed _ s _ m
  | parent m u _ v k ih => exact fun h => k (c.edge _ m _ u ih _ v h)

theorem bestCut {D : Selection} (c : Cut F D I) :
    leftOver F (prune F I) ⊆ leftOver F D := by
  intro a h
  obtain ⟨m,u⟩ := List.mem_filter.mp h
  have v : ¬omitted (prune F I) a.1 a.2 := of_decide_eq_true u
  have w : Need F I (val a.2) (seeAt a.1 (val a.2)) :=
    Classical.byContradiction v
  exact List.mem_filter.mpr ⟨m,decide_eq_true (least c w)⟩

def demand (F : List Gate) (G : List Gate) :=
  leftOver F (prune F (G.map val ++ (0::stage F)))

/-- All partial stage extensions yield simultaneous necessary inequalities.
The programs may choose any number of extra helpers. -/
theorem demandBound (p : Valid F) (w : readyList (0::stage F) G) :
    88 ≤ kept F + (demand F G).length + G.length :=
  (canonical _ _).bound p (List.Subset.refl _) w

theorem unavoidable (p : Valid F) (s : F.length ≤ 87) :
    ∃ g ∈ F, ∃ i ∈ usesAt F g, ∃ j ∈ usesAt F g, i ≠ j ∧
      Need F (0::stage F) (val g) (seeAt i (val g)) ∧
      Need F (0::stage F) (val g) (seeAt j (val g)) := by
  apply Classical.byContradiction;intro n
  apply (canonical F _).noFree p s
  intro g a i b j c h k
  exact Classical.byContradiction fun v =>
    n ⟨g,a,i,b,j,c,v,Classical.byContradiction h,Classical.byContradiction k⟩

/-- Terminal corrections are not needed if this minimum cut has at
most the original number of nonstage gates remaining. -/
theorem direct88 (p : Valid F) (w : readyList (0::stage F) G)
    (k : kept F + (demand F G).length + G.length ≤ F.length) : 88 ≤ F.length :=
  Nat.le_trans (demandBound p w) k

end
end MC.Cut.Strip.Replay
