import LensCore
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}
theorem ordinary (p : Valid F) (s : i ∈ positions) (a : ¬dropHigh i) : Supports F i := by
  have y := (boxInfo (stage F) i F).2.1
  rw [if_neg a] at y
  intro x m _
  exact fromStage p s (y ▸ m)

theorem support (p : Valid F) (s : i ∈ positions) : Supports F i := by
  by_cases a : dropHigh i
  · have t : i = 1 ∨ i = 4 := by simpa [dropHigh] using a
    have m1 : i-1 ∈ positions := by rcases t with rfl|rfl <;> decide
    have m2 : ¬dropHigh (i-1) := by rcases t with rfl|rfl <;> decide
    intro x m h
    have y := (boxInfo (stage F) i F).2.1
    rw [if_pos a] at y
    by_cases b : x ∈ stage F
    · exact fromStage p s b
    obtain ⟨d,e⟩ := sameView a ((y _ m).resolve_left b)
    obtain ⟨g,f,v,_⟩ := ((boxInfo (stage F) i F).2.2 x m).resolve_left b
    have r : x ∈ wires F := v ▸ tailVal (List.mem_map_of_mem f)
    have u : usedAt F (i-1) x := by
      rcases t with rfl|rfl
      · exact borrowed (i:=0) (.inl rfl) m h
      exact borrowed (i:=3) (.inr rfl) m h
    have k := (run p m1 (ordinary p m1 m2) (List.Subset.refl _) p.ok.1).2 _ r u
    rw [Bundle.plain _ m2,←d] at k
    by_cases z : seeAt i x = 0
    · rw [z];exact List.mem_cons_self
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr;right
    rw [Bundle.carry,if_pos a]
    exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp k).imp_right
      (fun b => (List.mem_cons.mp b).resolve_left z)),beq_iff_eq.mpr e⟩
  exact ordinary p s a

theorem validPlan (p : Valid F) : Bundle.Valid (plan F) := by
  have q (j) (a : j ∈ positions) := run p a (support p a) (List.Subset.refl _) p.ok.1
  refine ⟨p.ok.1,p.fr,fun j a => (q j a).1,?_⟩
  intro j a x m
  have k := (q j a).2 x (p.ok.2 _ ((Zones.zoneSeeds _ a).2.2 m)) (selected m)
  rw [dest a m] at k
  exact k

def amount (F : List Gate) (i : Nat) := (F.filter (payAt F i)).length
def cost (F : List Gate) := kept F + (positions.map (amount F)).sum

theorem projected88 (p : Valid F) : 88 ≤ cost F := by
  have t : Bundle.size (plan F) = amount F := by
    funext i;unfold Bundle.size plan sliced amount;simp
  have k := Bundle.cost88 (validPlan p)
  rw [Bundle.totalCost,t] at k
  exact k

def hits (F : List Gate) (g : Gate) := positions.filter fun i => payAt F i g
def loadAt (F : List Gate) (g : Gate) := retained F g + (hits F g).length
def excess (F : List Gate) (g : Gate) := loadAt F g - 1
def blanks (F : List Gate) := (F.map fun g => 1 - loadAt F g).sum
def copies (F : List Gate) := (F.map (excess F)).sum
theorem recount (F : List Gate) :
    (F.map (loadAt F)).sum = (F.filter fun g => (stage F).contains (val g)).length +
      (positions.map (amount F)).sum := by
  suffices ∀ G : List Gate, (G.map (loadAt F)).sum =
      (G.filter fun g => (stage F).contains (val g)).length +
        (positions.map fun j => (G.filter (payAt F j)).length).sum from this F
  intro G
  induction G with
  | nil =>
    rw [List.map_nil,List.sum_nil,List.filter_nil,List.length_nil,Nat.zero_add]
    exact (zeros (by intro x m;obtain ⟨j,_,rfl⟩ := List.mem_map.mp m;rfl)).symm
  | cons g G ih =>
    have cross (s : List Nat) :
        (s.map fun j => ((g::G).filter (payAt F j)).length).sum =
        (s.filter fun j => payAt F j g).length + (s.map fun j => (G.filter (payAt F j)).length).sum := by
      induction s with
      | nil => simp
      | cons j s k =>
        rw [List.map_cons,List.sum_cons,k,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
        cases payAt F j g <;> simp <;> omega
    rw [List.map_cons,List.sum_cons,ih,List.filter_cons,cross,loadAt,hits,retained]
    by_cases e : val g ∈ stage F <;> simp [e] <;> omega

theorem balance (F : List Gate) : F.length + copies F = cost F + blanks F := by
  change _ = (F.filter fun g => (stage F).contains (val g)).length +
    (positions.map (amount F)).sum + _
  rw [←recount]
  unfold copies blanks
  suffices ∀ G : List Gate, G.length + (G.map (excess F)).sum =
      (G.map (loadAt F)).sum + (G.map fun g => 1 - loadAt F g).sum from this _
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons];rw [excess];omega


theorem hitsSub (F : List Gate) (g : Gate) : hits F g ⊆ usesAt F g := by
  intro i h
  obtain ⟨m,n⟩ := List.mem_filter.mp h
  exact List.mem_filter.mpr ⟨m,(Bool.and_eq_true_iff.mp n).1⟩

theorem lighter (F : List Gate) (g : Gate) : loadAt F g ≤ weightAt F g := by
  have u : (hits F g).Nodup := (show positions.Nodup by decide).filter _
  exact Nat.add_le_add_left (subLen u (ys:=usesAt F g) (fun _ m => hitsSub F g m)) _

theorem sumsLe (F G : List Gate) : (G.map (loadAt F)).sum ≤ (G.map (weightAt F)).sum := by
  induction G with
  | nil => simp
  | cons g G ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (lighter _ _) ih

theorem lower (p : Valid F) : 88 + blanks F ≤ F.length + copies F := by
  have := projected88 p;have := balance F;omega

theorem shorter (F : List Gate) : cost F ≤ routedCost F := by
  have y := sumsLe F F
  rw [recount,Routes.recount] at y;exact y

#print axioms projected88

end
end MC.Cut.Strip.Lens
