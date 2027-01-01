import Physical
namespace MC.Cut.Strip.Fold.Triad.Physical
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 680000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}

variable {C D : List Nat}

/-- Actual projections of a clean private occurrence live in its window. -/
theorem inside (p : Valid F) (s : C ⊆ positions) (c : Clean F C) (m : g ∈ F)
    (a : i ∈ C) (q : privateAt F i g) : seeAt i (val g) = val g :=
  Lens.withinBlock p (s a) (c i a) (tailVal (List.mem_map_of_mem (f:=val) m))
    (Lens.nonstage (g:=g) (F:=F) (i:=i) (List.mem_filter.mpr ⟨s a,q⟩)) (Bool.and_eq_true_iff.mp q).1

theorem pureSingle (h : Pure x) : singleLane x := by
  apply List.all_eq_true.mpr
  intro i s
  apply Bool.or_eq_true_iff.mpr
  by_cases m : nib i x = 0
  · exact .inl (beq_iff_eq.mpr m)
  exact .inr (beq_iff_eq.mpr (h i s m))

theorem noOther (p : Valid F) (s : C ⊆ positions) (c : Clean F C)
    (m : g ∈ F) (t : j ∈ positions) (e : ∀ i ∈ C, block j ≠ block i)
    (q : val g ∈ primary (col j)) : ¬Taken F C g := by
  have b : ¬singleLane (val g) :=
    by
      have y : ∀ j ∈ positions, (primary (col j)).all (fun z => !singleLane z) = true := by native_decide
      simpa using List.all_eq_true.mp (y _ t) _ q
  rintro (v|⟨i,a,y⟩)
  · exact b (pureSingle ((stageInfo p.fr).2.2.1 _ v))
  have z := Flow.overlap (x:=val g) t (s a) (e i a) (inside p s c m a y)
  rw [dest (x:=val g) t q] at z; exact b z

def targets (D : List Nat) := D.flatMap fun j => primary (col j)

theorem targetsLen (D : List Nat) : (targets D).length = 4 * D.length := by
  unfold targets
  induction D with
  | nil => simp
  | cons j D ih =>
    rw [List.flatMap_cons,List.length_append,ih,List.length_cons]
    rw [show (primary (col j)).length = 4 from rfl]
    omega

theorem additional (p : Valid F) (s : C ⊆ positions) (n : C.Nodup) (c : Clean F C)
    (t : D ⊆ positions) (d : (targets D).Nodup)
    (e : ∀ j ∈ D, ∀ i ∈ C, block j ≠ block i) :
    kept F + (C.map (Routes.size F)).sum + 4 * D.length ≤ F.length := by
  let P := fun g : Gate => (targets D).contains (val g)
  have h := separate p s n c P (by
    intro g m y
    obtain ⟨j,u,q⟩ := List.mem_flatMap.mp (List.contains_iff_mem.mp y)
    exact noOther p s c m (t u) (e j u) q)
  have b : targets D ⊆ (F.filter P).map val := by
    intro x a
    obtain ⟨j,u,q⟩ := List.mem_flatMap.mp a
    have y := p.ok.2 x ((Zones.zoneSeeds _ (t u)).2.2 q)
    have z : x ∉ inputs :=
      by
        have y : ∀ j ∈ positions, (primary (col j)).all (fun z => !inputs.contains z) = true := by native_decide
        simpa using List.all_eq_true.mp (y _ (t u)) _ q
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((List.mem_append.mp y).resolve_right z)
    exact List.mem_map_of_mem (f:=val) (List.mem_filter.mpr ⟨m,List.contains_iff_mem.mpr a⟩)
  have r := MC.Sharing.length_le (ys:=(F.filter P).map val) d (fun _ m => b m)
  rw [targetsLen,List.length_map] at r
  omega

end
end MC.Cut.Strip.Fold.Triad.Physical
