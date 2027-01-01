import ReplayPair
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical
variable {D : Selection}

/-- A condition stated entirely on the original circuit. There is no
path-count or routed-cost premise. It allows arbitrary selections of
projected occurrences, including occurrences of singly used gates. -/
structure Cut (F : List Gate) (D : Selection) (I : Word) : Prop where
  fixed : ∀ i ∈ positions, ∀ x ∈ primary (col i), ¬D x x
  edge : ∀ g ∈ F, ∀ i ∈ usesAt F g, ¬omitted D i g →
    ∀ x, (x = g.1 ∨ x = g.2) → D x (seeAt i x) → seeAt i x ∈ I

/-- Projection copies which survive the cut, before simplification. -/
def leftOver (F : List Gate) (D : Selection) :=
  (slots F).filter fun a => decide (¬omitted D a.1 a.2)

theorem splitCount (F : List Gate) (D : Selection) :
    kept F + (leftOver F D).length + lossCount F D = routedCost F := by
  rw [Lens.raw,leftOver,lossCount,Nat.add_assoc]
  congr 1
  generalize slots F = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases v : omitted D a.1 a.2 <;> simp [v] at ih ⊢ <;> omega

theorem Cut.bound (p : Valid F) (b : Cut F D I) (u : I ⊆ G.map val ++ (0::stage F))
    (a : readyList (0::stage F) G) :
    88 ≤ kept F + (leftOver F D).length + G.length := by
  obtain ⟨P,z,t⟩ := beginBuild p
  have l : (0:Mask)::stage F ⊆ top P := fun _ m =>
    List.mem_cons.mpr ((List.mem_cons.mp m).imp_right fun w => z.cover w)
  obtain ⟨Q,d,_,v,f⟩ := runList z l a
  have j : BoundarySupply F Q.root D :=
    ⟨d.cover,b.fixed,fun _ m _ h n _ e k => v (u (b.edge _ m _ h n _ e k))⟩
  have r := j.price p d.wf d.fr
  have := splitCount F D
  unfold Bundle.totalCost at *
  omega

/-- No physical gate is allowed two surviving charges. -/
def Once (F : List Gate) (D : Selection) :=
  ∀ g ∈ F, ∀ i ∈ usesAt F g, ∀ j ∈ usesAt F g,
    ¬omitted D i g → ¬omitted D j g → i = j

theorem inject (p : Valid F) (w : Once F D) :
    kept F + (leftOver F D).length ≤ F.length := by
  let L := F.filter fun g => (stage F).contains (val g)
  let M := (leftOver F D).map Prod.snd
  have one (a : Spot) (m : a ∈ leftOver F D) :
      a.2 ∈ F ∧ a.1 ∈ usesAt F a.2 ∧ ¬omitted D a.1 a.2 := by
    obtain ⟨b,c⟩ := List.mem_filter.mp m
    exact ⟨(spotMem b).1,(spotMem b).2,of_decide_eq_true c⟩
  have nd : (L ++ M).Nodup := by
    refine List.nodup_append.mpr ⟨(gatesND p.fr).filter _,
      injMapND ((slotsDistinct p).filter _) ?_,?_⟩
    · rintro ⟨i,g⟩ m ⟨j,h⟩ n e
      change g = h at e;subst h
      obtain ⟨a,b,c⟩ := one _ m
      obtain ⟨_,d,k⟩ := one _ n
      exact Prod.ext (w _ a _ b _ d c k) rfl
    intro g m h n e
    subst h
    obtain ⟨a,y,rfl⟩ := List.mem_map.mp n
    exact nonstage (one a y).2.1 (List.contains_iff_mem.mp (List.mem_filter.mp m).2)
  have v : L ++ M ⊆ F := by
    intro g m
    rcases List.mem_append.mp m with a|a
    · exact (List.mem_filter.mp a).1
    obtain ⟨x,y,rfl⟩ := List.mem_map.mp a
    exact (one x y).1
  have a := subLen nd v
  unfold M at a
  rw [List.length_append,List.length_map] at a
  exact a

theorem Cut.physical (p : Valid F) (b : Cut F D I) (w : Once F D)
    (u : I ⊆ G.map val ++ (0::stage F)) (a : readyList (0::stage F) G) :
    88 ≤ F.length + G.length := by
  have := b.bound p u a
  have := inject p w
  omega

theorem Cut.noFree (p : Valid F) (l : F.length ≤ 87)
    (b : Cut F D ((0:Mask)::stage F)) : ¬Once F D := by
  intro w
  have := b.physical (G:=[]) p w (List.Subset.refl _) rfl
  simp at this;omega

end
end MC.Cut.Strip.Replay
