import HeatEight
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Core.Trim TwoHoles
open Triple (ext)
variable {i : Nat}

private theorem hotInAll (g : Gate) : heated g → allExt g := by
  intro h
  obtain ⟨n,t⟩ := Bool.and_eq_true_iff.mp h
  exact Bool.and_eq_true_iff.mpr ⟨n,bne_iff_ne.mpr (by
    have nz : edge g &&& in12 ≠ 0 := bne_iff_ne.mp t
    unfold in12 stripe at nz
    unfold ext stripe
    bv_decide)⟩

theorem fourCold (p : Valid F) (z : (F.filter aux2).length = 0) :
    4 + (F.filter heated).length ≤ (F.filter allExt).length := by
  let L := (labels F).map (fun x => ((0:Nib),x))
  have eq : L.map Prod.snd = labels F := by simp [L,List.map_map,Function.comp_def]
  let T := (F.filter allExt).map (fun g => ((0:Nib),edge g))
  have r : T.map Prod.snd = (F.filter allExt).map edge := by rw [List.map_map];rfl
  have w : ∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0 := by
    intro a m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,v⟩ := List.mem_filter.mp mg
    have y : g ∈ F.filter incoming := List.mem_filter.mpr ⟨l,(Bool.and_eq_true_iff.mp v).1⟩
    exact zeroAuxLabels p z eq _ (List.mem_map_of_mem (List.mem_map_of_mem y))
  have t := fourOutside p w (by
    rw [r]
    intro x m
    obtain ⟨g,mg,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,v⟩ := List.mem_filter.mp mg
    exact sumsContains (List.mem_map_of_mem (List.mem_filter.mpr ⟨l,(Bool.and_eq_true_iff.mp v).1⟩)))
  have pred : (fun g => touching1or2 ((0:Nib),edge g) && allExt g) = heated := by
    funext g
    apply Bool.eq_iff_iff.mpr
    exact ⟨fun h => Bool.and_eq_true_iff.mpr
      ⟨(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2).1,(Bool.and_eq_true_iff.mp h).1⟩,
      fun h => Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp h).2,hotInAll g h⟩⟩
  unfold T at t
  rw [List.filter_map,List.filter_filter,List.length_map,List.length_map] at t
  simpa only [Function.comp_def,pred] using t

theorem heatBound (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) : (F.filter heated).length ≤ 8 := by
  rcases num with n|n
  · exact heatEight p out n z
  have := fourCold p z
  omega

private theorem heatedAt (mi : i ∈ axes8) (m : g ∈ F.filter incoming) (b : (edge g).getLsbD i) :
    g ∈ F.filter heated := by
  obtain ⟨t,v⟩ := List.mem_filter.mp m
  refine List.mem_filter.mpr ⟨t,Bool.and_eq_true_iff.mpr ⟨v,bne_iff_ne.mpr ?_⟩⟩
  intro zero
  have h := bitOn12 mi (edge g)
  simp [zero,b] at h

/-- The eight heated labels are the input units, in some order. -/
theorem heatPerm (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) :
    (axes8.map MC.unit).Perm ((F.filter heated).map edge) := by
  apply Footprint.permOfLen (by decide)
  · intro x m
    obtain ⟨i,mi,rfl⟩ := List.mem_map.mp m
    obtain ⟨a,h,e⟩ := List.mem_map.mp (forcedInputBit p out z
      (L := (labels F).map fun x => ((0:Nib),x)) (by simp [List.map_map,Function.comp_def]) i mi)
    have j : a.2 ∈ labels F := by
      obtain ⟨x,k,rfl⟩ := List.mem_map.mp (List.mem_filter.mp
        (List.mem_filter.mp (List.mem_filter.mp h).1).1).1
      exact k
    obtain ⟨g,mg,r⟩ := List.mem_map.mp j
    exact List.mem_map.mpr ⟨g,heatedAt mi mg (by rw [r];exact (List.mem_filter.mp h).2),r.trans e⟩
  rw [List.length_map,List.length_map]
  exact heatBound p out num z

private theorem distinctEdges (nd : (F.map edge).Nodup) :
    ∀ g ∈ F, ∀ h ∈ F, edge g = edge h → g = h := by
  induction F with
  | nil => simp
  | cons a F ih =>
    obtain ⟨z,k⟩ := List.nodup_cons.mp nd
    intro g mg h mh e
    rcases List.mem_cons.mp mg with rfl|u <;> rcases List.mem_cons.mp mh with rfl|v
    · rfl
    · exact (z (List.mem_map.mpr ⟨_,v,e.symm⟩)).elim
    · exact (z (List.mem_map.mpr ⟨_,u,e⟩)).elim
    exact ih k _ u _ v e

theorem uniqueHeat (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15 ∨ (F.filter allExt).length = 12)
    (z : (F.filter aux2).length = 0) (i : Nat) (mi : i ∈ axes8) :
    ∃ g ∈ F.filter incoming, edge g = MC.unit i ∧ (edge g).getLsbD i ∧
      ∀ h ∈ F.filter incoming, (edge h).getLsbD i → h = g := by
  have perm := heatPerm p out num z
  obtain ⟨g,m,e⟩ := List.mem_map.mp (perm.mem_iff.mp (List.mem_map_of_mem mi))
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  refine ⟨g,List.mem_filter.mpr ⟨a,(Bool.and_eq_true_iff.mp b).1⟩,e,?_,?_⟩
  · rw [e]
    exact (show ∀ i ∈ axes8, (MC.unit i).getLsbD i = true by decide) _ mi
  intro h mh bh
  have member := heatedAt mi mh bh
  apply distinctEdges (perm.nodup (by decide)) _ member _ m
  rw [e]
  have j : edge h ∈ axes8.map MC.unit := perm.mem_iff.mpr (List.mem_map_of_mem member)
  have input : edge h ∈ inputs := (show axes8.map MC.unit ⊆ inputs by decide) j
  rcases List.mem_append.mp mi with r|r
  · exact (axisInfo (t:=1) (by decide) r).2.1 _ input bh
  exact (axisInfo (t:=2) (by decide) r).2.1 _ input bh
end MC.Cut.Strip.Fold.Triad.Exterior
