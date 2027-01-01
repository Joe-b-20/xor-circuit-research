import RightCost
import ZoneBuild
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}

theorem twelveThird (p : Local F)
    (s : delta F 4 = 0) : 12 ≤ (F.filter (active3)).length := by
  obtain ⟨A,w,_,u,b⟩ := replay3 p (List.Subset.refl _) p.ok.1
  have q := needFour p s u
  have l : goals ⊆ wires A := by
    have f : goals = (primary (col 3)).map image ∧
        (primary (col 3)).all (fun x => image x != 0) := by native_decide
    rw [f.1]
    intro x m
    obtain ⟨y,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,h⟩ := output3 p d
    exact u _ k h (bne_iff_ne.mp (List.all_eq_true.mp f.2 _ d))
  have v : Sealed (wires A) A := fun g m _ =>
    ⟨allWires w m (by simp [eqn]),allWires w m (by simp [eqn])⟩
  have a := Twelve.twelve w v (List.Subset.refl _) l q
  have t : A.filter (region (wires A)) = A.filter (fun g => low (val g) != 0) := by
    apply List.filter_congr
    intro g m
    have d : val g ∈ wires A := tailVal (List.mem_map_of_mem m)
    simp [region,d]
  rw [area,t] at a;omega

theorem insideRun (p : Local F) (u : j ∈ positions) :
    ∃ Q, containsAll (0::((box (stage F) j F).filter (insideZone j))) Q ∧
      primary (col j) ⊆ Q.map val ++ (0::((box (stage F) j F).filter (insideZone j))) ∧ Q.length = size F j := by
  let J := ((box (stage F) j F).filter (insideZone j))
  have got : ∀ G : List Gate, ∀ x ∈ wires G, insideZone j x →
      x ∈ (G.filter (privateAt F j)).map val ++ (0::J) := by
    intro G x h a
    by_cases b : x ∈ J
    · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ b))
    rcases List.mem_append.mp h with d|d
    · obtain ⟨k,m,rfl⟩ := List.mem_map.mp d
      exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr
        ⟨m,Bool.and_eq_true_iff.mpr ⟨a,by simpa [J,a] using b⟩⟩)))
    exact (b (List.mem_filter.mpr ⟨(boxInfo _ _ _).1 ((stageInfo p.fr).1 d),a⟩)).elim
  refine ⟨F.filter (privateAt F j),?_,?_,rfl⟩
  · suffices ∀ G : List Gate, G ⊆ F → wellFormed G →
        containsAll (0::J) (G.filter (privateAt F j)) from this _ (List.Subset.refl _) p.ok.1
    intro G
    induction G with
    | nil => exact fun _ _ => True.intro
    | cons k G ih =>
      intro sub w
      obtain ⟨a,b⟩ := List.cons_subset.mp sub
      obtain ⟨⟨l,r⟩,s⟩ := wf_cons.mp w
      rw [List.filter_cons];split
      next h =>
        obtain ⟨d,e⟩ := p.closed _ a _ u (Bool.and_eq_true_iff.mp h).1
        exact ⟨got G _ l d,got G _ r e,ih b s⟩
      exact ih b s
  intro x m
  exact got _ x (p.ok.2 _ ((zoneSeeds _ u).2.2 m)) (List.all_eq_true.mp (zoneSeeds _ u).2.1 x m)

theorem setup (p : Local F) : Sealed (ground F) F ∧ goals ⊆ ground F := by
  constructor
  · have y : Sealed (ground F) F := by
      intro g m a
      obtain ⟨l,r⟩ := p.closed _ m 0 (by decide) (List.mem_filter.mp a).2
      exact ⟨List.mem_filter.mpr ⟨allWires p.ok.1 m (by simp [eqn]),l⟩,
        List.mem_filter.mpr ⟨allWires p.ok.1 m (by simp [eqn]),r⟩⟩
    exact y
  · have z : goals ⊆ ground F := by
      intro x m
      have a := zoneSeeds 0 (by decide)
      exact List.mem_filter.mpr ⟨p.ok.2 _ (a.2.2 m), List.all_eq_true.mp a.2.1 _ m⟩
    exact z

end MC.Cut.Strip.Zones
