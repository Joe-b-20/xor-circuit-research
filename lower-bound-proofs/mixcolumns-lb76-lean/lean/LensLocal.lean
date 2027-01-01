import LensBlocks
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

variable {r t : Nat} {h : Gate}

/-- A nonstage charge whose value contains a bit outside its window. -/
def crosses (F : List Gate) (r : Nat) := ∃ i g, g ∈ F ∧ i ∈ usesAt F g ∧ block i = r ∧
  seeAt i (val g) ≠ val g
def affected (F : List Gate) := blocks.filter fun r => decide (crosses F r)

theorem blockMem (s : i ∈ positions) : block i ∈ blocks :=
  (show ∀ j ∈ positions, block j ∈ blocks by native_decide) i s

theorem anyBad (p : Valid F) (u : 0 < repeats F) : 0 < (affected F).length := by
  obtain ⟨g,m,i,v,z⟩ := outside p u
  exact List.length_pos_of_mem (a:=block i) (List.mem_filter.mpr
    ⟨blockMem (List.mem_filter.mp v).1,decide_eq_true ⟨i,g,m,v,rfl,z⟩⟩)

theorem originIn (p : Valid F) (a : crosses F r) :
    ∃ t i h, entry F t i h ∧ (val h).getLsbD t ∧ block i = r := by
  obtain ⟨i,g,m,u,rfl,z⟩ := a
  obtain ⟨t,v,e⟩ := getBit z
  obtain ⟨d,q⟩ := List.mem_filter.mp u
  obtain ⟨j,h,b,c,k,_⟩ := origin p (tailVal (List.mem_map_of_mem m)) d v
    (Bool.and_eq_true_iff.mp q).1 (nonstage u) e
  exact ⟨t,j,h,b,c,k⟩

theorem twoSlots {u : Policy} (m : g ∈ F) (s : i ∈ usesAt F g) (a : ¬pay F u i g)
    (n : h ∈ F) (v : j ∈ usesAt F h) (b : ¬pay F u j h) (d : g ≠ h)
    (e : block i = r) (l : block j = r) : 2 ≤ lostIn F r u := by
  let M := (slots F).filter fun w => (block w.1 == r) && !(pay F u w.1 w.2)
  have w : [(i,g),(j,h)] ⊆ M := by
    intro x o
    simp only [List.mem_cons,List.not_mem_nil,or_false] at o
    rcases o with rfl|rfl
    · exact List.mem_filter.mpr ⟨slot m s,by simpa [e] using a⟩
    exact List.mem_filter.mpr ⟨slot n v,by simpa [l] using b⟩
  exact subLen (show [(i,g),(j,h)].Nodup by simp [d]) (ys:=M) (fun _ x => w x)

theorem rescueIn (p : Valid F) (a : crosses F r) :
    ∃ u, permitted F r u ∧ 2 ≤ lostIn F r u := by
  obtain ⟨t,i,h,e,b,c⟩ := originIn p a
  by_cases z : ∀ j g, block j = r → entry F t j g → g = h
  · obtain ⟨j,g,m,v,d,k,l,n⟩ := nextUse p e b
    refine ⟨some (t,h),⟨b,z⟩,twoSlots e.1 e.2.1 ?_ m v ?_ n c (l.trans c)⟩
    · intro y
      have u : changeAt t h i (val h) = 0 := by rw [changeAt,if_pos ⟨e.2.2.1,b⟩];simp
      simp only [pay,neededAt,Bool.and_eq_true,bne_iff_ne] at y
      exact y.1.1 u
    intro y
    have u : changeAt t h j (val h) = 0 := by rw [changeAt,if_pos ⟨d,b⟩];simp
    simp only [pay,neededAt,Bool.and_eq_true,bne_iff_ne] at y
    rcases k with k|k
    · rw [k] at u;exact y.1.2 u
    rw [k] at u;exact y.2 u
  obtain ⟨j,k⟩ := Classical.not_forall.mp z
  obtain ⟨g,k⟩ := Classical.not_forall.mp k
  obtain ⟨j1,k⟩ := Classical.not_imp.mp k
  obtain ⟨o,k⟩ := Classical.not_imp.mp k
  exact ⟨none,True.intro,twoSlots o.1 o.2.1 (lostEntry p o) e.1 e.2.1 (lostEntry p e) k j1 c⟩

def creditAt (F : List Gate) (r : Nat) :=
  max (if crosses F r then 2 else 0) (lostIn F r none)
def discount (F : List Gate) := (blocks.map (creditAt F)).sum

theorem discounted88 (p : Valid F) : 88 + discount F ≤ routedCost F := by
  apply additive p (creditAt F);intro r
  by_cases h : crosses F r
  · obtain ⟨u,k,a⟩ := rescueIn p h
    rw [creditAt,if_pos h]
    by_cases m : 2 ≤ lostIn F r none
    · exact ⟨none,True.intro,by omega⟩
    exact ⟨u,k,by omega⟩
  exact ⟨none,True.intro,by simp [creditAt,h]⟩

theorem discountBound (F : List Gate) : 2 * (affected F).length ≤ discount F := by
  unfold affected discount
  generalize blocks = L
  induction L with
  | nil => simp
  | cons r L ih =>
    rw [List.filter_cons,List.map_cons,List.sum_cons]
    have a : (if crosses F r then 2 else 0) ≤ creditAt F r := Nat.le_max_left _ _
    by_cases b : crosses F r
    · rw [if_pos b] at a
      rw [if_pos (decide_eq_true b),List.length_cons];omega
    rw [if_neg (fun e => b (of_decide_eq_true e))];omega

theorem spread (p : Valid F) : 88 + 2 * (affected F).length ≤ routedCost F := by
  have := discounted88 p;have := discountBound F;omega

theorem physical (p : Valid F) :
    88 + absent F + discount F ≤ F.length + repeats F := by
  have := discounted88 p;have := Routes.balance F;omega

theorem enoughSavings (p : Valid F) (v : repeats F ≤ absent F + discount F) :
    88 ≤ F.length := by have := physical p;omega

#print axioms spread
#print axioms discounted88

end
end MC.Cut.Strip.Lens
