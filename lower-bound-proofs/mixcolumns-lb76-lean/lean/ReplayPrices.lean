import ReplayWindows
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

open Classical

def CanBuy (F : List Gate) (x : Mask) (n : Nat) :=
  ∃ G : List Gate, readyList (0::stage F) G ∧
    x ∈ G.map val ++ (0::stage F) ∧ G.length ≤ n

theorem buyFree (m : x ∈ (0:Mask)::stage F) : CanBuy F x 0 :=
  ⟨[],rfl,m,Nat.le_refl _⟩

theorem buyOne (a : y ∈ (0:Mask)::stage F) (b : z ∈ (0:Mask)::stage F)
    (c : singleLane x) (e : y ^^^ z = x) : CanBuy F x 1 := by
  subst x
  exact ⟨[(y,z)],by simp only [readyList,Bool.and_eq_true,List.contains_iff_mem,val];exact ⟨⟨⟨a,b⟩,c⟩,True.intro⟩,List.mem_cons_self,Nat.le_refl _⟩

theorem laneWitness (a : singleLane x) : ∃ i ∈ positions, x &&& stripe i = x := by
  by_cases e : x = 0
  · exact ⟨0,by decide,by simp [e]⟩
  obtain ⟨i,s,h⟩ := Lens.someLane e
  exact ⟨i,s,singleOK a i s h⟩

theorem readyMore (a : readyList I G) (u : I ⊆ J) : readyList J G := by
  induction G generalizing I J with
  | nil => rfl
  | cons g G ih =>
    simp only [readyList,Bool.and_eq_true,List.contains_iff_mem] at a ⊢
    exact ⟨⟨⟨u a.1.1.1,u a.1.1.2⟩,a.1.2⟩,ih a.2 (List.cons_subset.mpr
      ⟨List.mem_cons_self,fun _ m => List.mem_cons_of_mem _ (u m)⟩)⟩

theorem buyOf (p : Valid F) (w : readyList I G)
    (u : x ∈ G.map val ++ I) (l : G.length ≤ t)
    (a : I ⊆ (0:Mask)::inputs ∨ I ⊆ (0:Mask)::stage F) : CanBuy F x t := by
  have b : I ⊆ (0:Mask)::stage F := by
    rcases a with d|d
    · exact fun _ m => List.mem_cons.mpr ((List.mem_cons.mp (d m)).imp_right
        fun h => (stageInfo p.fr).1 h)
    exact d
  exact ⟨G,readyMore w b,List.mem_append.mpr ((List.mem_append.mp u).imp_right
    fun h => b h),l⟩

theorem basicBuy (p : Valid F) (s : i ∈ positions) (h : x &&& stripe i = x) :
    CanBuy F x 3 ∧ (x ≠ stripe i → CanBuy F x 2) := by
  have table : ∀ j ∈ positions, ∀ u : Nib,
      let G := combine (atoms j u)
      readyList (0::inputs) G ∧ (G.map val ++ (0::inputs)).contains (spread j u) ∧
      G.length ≤ 3 ∧ (spread j u ≠ stripe j → G.length ≤ 2) := by native_decide
  obtain ⟨w,m,a,b⟩ := table i s (nib i x)
  rw [spreadEq s h] at m b
  exact ⟨buyOf p w (List.contains_iff_mem.mp m) a (.inl (List.Subset.refl _)),
    fun k => buyOf p w (List.contains_iff_mem.mp m) (b k) (.inl (List.Subset.refl _))⟩

/-- Any proper helper on the stripe lowers the three-gate worst case. -/
theorem fullBuy (p : Valid F) (s : i ∈ positions) (h : y &&& stripe i = y)
    (m : y ∈ stage F) (e : y ∉ (0:Mask)::inputs) : CanBuy F (stripe i) 2 := by
  have table : ∀ j ∈ positions, ∀ u : Nib, spread j u ∉ (0:Mask)::inputs →
      let G := combine (spread j u :: atoms j (u ^^^ 15))
      let I := spread j u :: (0:Mask) :: inputs
      readyList I G ∧ (G.map val ++ I).contains (stripe j) ∧ G.length ≤ 2 := by
    native_decide
  have z := table i s (nib i y)
  rw [spreadEq s h] at z
  obtain ⟨w,v,n⟩ := z e
  exact buyOf p w (List.contains_iff_mem.mp v) n (.inr (List.cons_subset.mpr
    ⟨List.mem_cons_of_mem _ m,fun _ b => List.mem_cons.mpr
      ((List.mem_cons.mp b).imp_right fun k => (stageInfo p.fr).1 k)⟩))

theorem CanBuy.use (a : CanBuy F x t) (b : Build F P) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ x ∈ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + t := by
  obtain ⟨G,w,k,l⟩ := a
  have e : (0:Mask)::stage F ⊆ top P := fun _ m =>
    List.mem_cons.mpr ((List.mem_cons.mp m).imp_right fun u => b.cover u)
  obtain ⟨Q,d,v,u,h⟩ := runList b e w
  exact ⟨Q,d,v,u k,by omega⟩

theorem twoPrices (q : Exact F T r) (e : limits F T = [x,y])
    (a : CanBuy F x i) (b : CanBuy F y j) :
    88 + Routes.absent F ≤ F.length + (i+j) := by
  obtain ⟨P,z,n⟩ := beginBuild q.valid
  obtain ⟨Q,d,_,m,l⟩ := a.use z
  obtain ⟨R,c,f,u,v⟩ := b.use d
  have h : limits F T ⊆ top R := by rw [e];simp [f m,u]
  apply tipPrice q c.wf c.fr c.cover h
  unfold Bundle.totalCost at *;omega

end
end MC.Cut.Strip.Replay
