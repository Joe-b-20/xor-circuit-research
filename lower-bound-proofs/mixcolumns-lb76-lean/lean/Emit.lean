import PathTime
import SpareFlow
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}


private theorem backwards (p : Valid F) (u : g ∈ F)
    (e : Exterior.early F L) : Exterior.early F (pushBoth g L) := by
  have mk (x : Mask) (t : stamp F x < stamp F (val g))
      (R : List (Nib × Mask)) (r : Exterior.early F R) :
      Exterior.early F ((hit (val g) L, x)::R) := by
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Exterior.beforeEdge _ _ t (fun _ v => (e _ v).1),
        Exterior.beforeEdge _ _ t (fun _ v => (e _ v).2.1),
        Exterior.beforeEdge _ _ t (fun _ v => (e _ v).2.2.1),
        Exterior.beforeEdge _ _ t (fun _ v => (e _ v).2.2.2)⟩
    exact r _ m
  obtain ⟨a,b⟩ := stampEarly p.ok.1 p.fr u
  exact mk _ a _ (mk _ b _ (fun _ m => e _ (List.mem_filter.mp m).1))

private theorem preservesSpan (g : Gate) (L : List (Nib × Mask)) :
    L.map Prod.snd ⊆ sums ((pushBoth g L).map Prod.snd) := by
  intro x m
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
  by_cases d : v.2 = val g
  · rw [d,val]
    apply Innovations.add <;> apply sumsContains
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact sumsContains (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨h,bne_iff_ne.mpr d⟩))))

private def available (G : List Gate) (L : List (Nib × Mask)) :=
  ∀ a ∈ L, Triple.quiet a.2 ∧
    (a.2 ∈ wires G ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0)

/-- Follow all references to auxiliary quiet wires backwards. The trace
leaves earlier output references intact and preserves the span of the labels. -/
private theorem emitAux (p : Valid F) (cl : Clean F [5,6,7]) (sp : ordinarySpare F)
    (sub : G ⊆ F) (wf : wellFormed G) (w : available G L)
    (e : Exterior.early F L) (k : Exterior.known L U) :
    ∃ T V, (∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) ∧
      Exterior.early F T ∧ Exterior.known T V ∧
      (∀ i, Exterior.single i → Exterior.subsum T i = Exterior.subsum L i) ∧
      T.length + V.length ≤ L.length + U.length + (G.filter aux2).length ∧
      L.map Prod.snd ⊆ sums (T.map Prod.snd) := by
  induction G generalizing L U with
  | nil =>
    exact ⟨L,U,fun _ m => (w _ m).2,e,k,fun _ _ => rfl,Nat.le_refl _,fun _ v => sumsContains v⟩
  | cons g G ih =>
    obtain ⟨sg,st⟩ := List.cons_subset.mp sub
    obtain ⟨⟨pl,pr⟩,wt⟩ := wf_cons.mp wf
    have tail (a) (m : a ∈ L) (d : a.2 ≠ val g) :
        Triple.quiet a.2 ∧
        (a.2 ∈ wires G ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) := by
      obtain ⟨q,v⟩ := w a m
      exact ⟨q,v.imp_left (fun j => (List.mem_cons.mp j).resolve_left d)⟩
    by_cases good : aux2 g ∧ val g ∈ L.map Prod.snd
    · obtain ⟨b,m⟩ := good
      obtain ⟨l,r⟩ := auxParents p cl sp sg b
      have tr : available G (pushBoth g L) := by
        intro a v
        rcases List.mem_cons.mp v with rfl|v
        · exact ⟨l,.inl pl⟩
        rcases List.mem_cons.mp v with rfl|v
        · exact ⟨r,.inl pr⟩
        obtain ⟨j,f⟩ := List.mem_filter.mp v
        exact tail a j (bne_iff_ne.mp f)
      obtain ⟨V,q,z⟩ := pushCount m k
      obtain ⟨T,D,A,B,C,Q,Z,Y⟩ := ih st wt tr (backwards p sg e) q
      refine ⟨T,D,A,B,C,fun i o => (Q i o).trans (pushEq _ i o),?_,?_⟩
      · rw [List.filter_cons,if_pos b,List.length_cons];omega
      exact List.Subset.trans (preservesSpan g L) (Innovations.included (fun _ h => Y h))
    have tr : available G L := by
      intro a m
      by_cases d : a.2 = val g
      · have q := (w _ m).1
        refine ⟨q,?_⟩
        by_cases t : a.2 ∈ primary (col 2)
        · exact .inr (.inl t)
        by_cases z : a.2 &&& in12 = 0
        · exact .inr (.inr z)
        exfalso;apply good
        refine ⟨?_,List.mem_map.mpr ⟨a,m,d⟩⟩
        unfold aux2;rw [← d];simp [q,t];exact z
      exact tail a m d
    obtain ⟨T,V,A,B,C,Q,Z,Y⟩ := ih st wt tr e k
    refine ⟨T,V,A,B,C,Q,?_,Y⟩
    rw [List.filter_cons];split
    · rw [List.length_cons];omega
    exact Z

theorem emit (p : Valid F) (cl : Clean F [5,6,7]) (sp : ordinarySpare F)
    (w : ∀ a ∈ L, a.2 ∈ wires F ∧ Triple.quiet a.2)
    (e : Exterior.early F L) (k : Exterior.known L U) :
    ∃ T V, (∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) ∧
      Exterior.early F T ∧ Exterior.known T V ∧
      (∀ i, Exterior.single i → Exterior.subsum T i = Exterior.subsum L i) ∧
      T.length + V.length ≤ L.length + U.length + (F.filter aux2).length ∧
      L.map Prod.snd ⊆ sums (T.map Prod.snd) :=
  emitAux p cl sp (List.Subset.refl F) p.ok.1 (fun a m => ⟨(w a m).2,.inl (w a m).1⟩) e k

end
end MC.Cut.Strip.Fold.Triad.TwoHoles
