import StripCount
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2700000
set_option maxRecDepth 7600
variable {F T : List Gate} {U : Word} {tag : Gate → Mask} {g : Gate} {j : Nat}

def spare (F : List Gate) (tag : Gate → Mask) (g : Gate) :=
  1 - load F tag g
def excessSites (F : List Gate) (tag : Gate → Mask) (g : Gate) :=
  load F tag g - 1
def unusedGates (F : List Gate) (tag : Gate → Mask) := (F.map (spare F tag)).sum
def duplicates (F : List Gate) (tag : Gate → Mask) := (F.map (excessSites F tag)).sum

theorem transfer (F : List Gate) (tag : Gate → Mask) :
    (F.map (load F tag)).sum + unusedGates F tag = F.length + duplicates F tag := by
  suffices ∀ L : List Gate, (L.map (load F tag)).sum + (L.map (spare F tag)).sum =
      L.length + (L.map (excessSites F tag)).sum from this F
  intro L
  induction L with
  | nil => rfl
  | cons g L ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons]
    unfold spare excessSites at *;omega

theorem certificates (p : Forward F U) (eq : U = F.map tag) :
    ∃ K : List (Gate × Nat), K.Nodup ∧ (∀ k ∈ K, k.1 ∈ F ∧ Affected F tag k.1 k.2) ∧
      duplicates F tag ≤ K.length := by
  suffices ∀ G : List Gate, G ⊆ F → G.Nodup → ∃ K : List (Gate × Nat),
      K.Nodup ∧ (∀ k ∈ K, k.1 ∈ G ∧ Affected F tag k.1 k.2) ∧
      (G.map (excessSites F tag)).sum ≤ K.length from this F (List.Subset.refl _) (gatesND p.fr)
  intro G
  induction G with
  | nil => exact fun _ _ => ⟨[],by simp⟩
  | cons g G ih =>
    intro s d
    obtain ⟨m,u⟩ := List.cons_subset.mp s
    obtain ⟨r,n⟩ := List.nodup_cons.mp d
    obtain ⟨L,h,a,b⟩ := ih u n
    obtain ⟨J,t,v,z⟩ := chooseSites p eq m
    let P := J.map (Prod.mk g)
    have left : ∀ k ∈ P, k.1 = g ∧ Affected F tag k.1 k.2 := by
      intro k i
      obtain ⟨j,l,rfl⟩ := List.mem_map.mp i
      exact ⟨rfl,v j l⟩
    refine ⟨P ++ L,List.nodup_append.mpr ⟨?_,h,?_⟩,?_,?_⟩
    · simpa [P,List.Nodup,List.pairwise_map] using t
    · intro x i y j e
      subst y
      exact r ((left _ i).1 ▸ (a _ j).1)
    · intro x i
      rcases List.mem_append.mp i with l|l
      · exact ⟨List.mem_cons.mpr (.inl (left _ l).1),(left _ l).2⟩
      exact ⟨List.mem_cons_of_mem _ (a _ l).1,(a _ l).2⟩
    rw [List.map_cons,List.sum_cons,List.length_append,show P.length = J.length from List.length_map _]
    unfold excessSites at *;omega

theorem positionBound (p : Forward F U) (eq : U = F.map tag) (h : j ∈ positions) :
    billAt j ≤ feeAt (stage F) j + volume F tag j + 4 := by
  obtain ⟨a,_,q,s,_⟩ := stageInfo p.fr
  obtain ⟨Q,w,o,v⟩ := usableForward p eq (a.trans (boxInfo _ j F).1) (sealBox p.fr s j) h
  have b := runBound h q F w o
  let J := box (stage F) j F
  have r : portion J tag F j ≤ volume F tag j + saving J F tag j :=
    partitionEach (pay J tag j) (saved J F tag j) F
  unfold J at r
  omega

theorem loadFloor (p : Forward F U) (eq : U = F.map tag) :
    83 + unused F + unusedGates F tag ≤ F.length + duplicates F tag := by
  rw [← transfer]
  apply Nat.add_le_add_right
  apply chargeFloor p.fr
  intro j h
  exact positionBound p eq h
end MC.Cut.Strip
