import ZoneCore
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}

def ground (F : List Gate) := (wires F).filter (insideZone 0)

theorem hasBasis (p : Local F) (s : delta F 1 = 0) : spans (diagIn (ground F)) := by
  have a : spans (diagIn (pool F)) := by
    obtain ⟨Q,w,o,v⟩ := groupRun p (j:=1) (by decide)
    apply forceBasis (Back.purePlus p.fr) _ w o
    · rw [Back.bookUnit]
      have y : feeAt (stage F) 1 = L Kind.first (book 1 (stage F)) := by
        rw [feeAt,if_pos (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero]
      rw [delta,y,show billAt 1 = 14 by decide] at s
      omega
    have y := (boxInfo (stage F) 1 F).2.1
    rw [if_pos (by decide)] at y
    intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inl List.mem_cons_self
    exact (y _ t).imp_left fun b => List.mem_cons_of_mem _ b
  have k : diagIn (ground F) = diagIn (pool F) := by
    apply List.filter_congr
    intro x m
    have e := List.all_eq_true.mp (show both.all (insideZone 0) by native_decide) _ m
    apply Bool.eq_iff_iff.mpr
    rw [List.contains_iff_mem,List.contains_iff_mem]
    constructor
    · intro l
      have c := confined p (by decide) e
      have t : Confined F 1 x := by
        intro y u v
        exact (show (seed (project 0) false).all (seed (project 1) false).contains by native_decide
          |> List.all_eq_true.mp |> fun z => List.contains_iff_mem.mp (z y (c y u v)))
      exact confinedPair p.ok.1 p.fr (List.mem_filter.mp l).1 (by decide) (by decide) (by decide) c t
    exact fun l => List.mem_filter.mpr ⟨(poolFacts p.fr).2.1 l,e⟩
  rw [k];exact a

theorem areaBound (_p : Local F) : area (ground F) F ≤ area (stage F) F + size F 0 := by
  have e := (boxInfo (stage F) 0 F).2.1
  rw [if_neg (by decide)] at e
  suffices ∀ G : List Gate, area (ground F) G ≤ area (stage F) G +
      (G.filter (privateAt F 0)).length from this F
  intro G
  induction G with
  | nil => simp [area]
  | cons g G ih =>
    unfold area at *
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    split
    next v =>
      obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp v
      have a := (List.mem_filter.mp (List.contains_iff_mem.mp l)).2
      by_cases b : val g ∈ stage F
      · have z : region (stage F) g := Bool.and_eq_true_iff.mpr ⟨List.contains_iff_mem.mpr b,r⟩
        rw [if_pos z];split <;> simp only [List.length_cons] <;> omega
      have z : privateAt F 0 g := by simp [privateAt,a,e,b]
      rw [if_pos z];split <;> simp only [List.length_cons] <;> omega
    split <;> split <;> (try simp only [List.length_cons]) <;> omega

theorem pairZero (p : Local F) : 1 ≤ margin F 0 + delta F 0 + delta F 1 := by
  by_cases h : delta F 1 = 0
  · have y : Sealed (ground F) F := by
      intro g m a
      obtain ⟨l,r⟩ := p.closed _ m 0 (by decide) (List.mem_filter.mp a).2
      exact ⟨List.mem_filter.mpr ⟨allWires p.ok.1 m (by simp [eqn]),l⟩,
        List.mem_filter.mpr ⟨allWires p.ok.1 m (by simp [eqn]),r⟩⟩
    have z : goals ⊆ ground F := by
      intro x m
      have a := zoneSeeds 0 (by decide)
      exact List.mem_filter.mpr ⟨p.ok.2 _ (a.2.2 m), List.all_eq_true.mp a.2.1 _ m⟩
    have a := counted p.ok.1 p.fr y List.filter_sublist.subset z (hasBasis p h)
    have b := (margins p.fr).2.1
    have c := areaBound p
    rw [delta,show billAt 0 = 14 by decide]
    omega
  omega
end MC.Cut.Strip.Zones
