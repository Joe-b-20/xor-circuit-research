import BridgeOne
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 4200000
variable {gs : List Gate} {x y v w h i : Mask}

theorem loadedShort (gs : List Gate) : Lane.loaded true gs ⊆ close gs := by
  intro l m
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  have k : localZ true gs l = 3 := of_decide_eq_true b
  apply List.mem_filter.mpr
  refine ⟨a,decide_eq_true (four (gs:=gs) (List.mem_filter.mpr ⟨a,decide_eq_true ?_⟩))⟩
  intro t
  simp [localZ,t,total] at k

theorem partHoles {R Q : Word} (wf : wellFormed gs) (fr : Fresh gs)
    (r : R.Nodup) (q : Q.Nodup) (s : R ⊆ Q) (a : R ⊆ Lane.loaded true gs) :
    Lane.lostPairs R.length ≤ (holes true gs Q).length := by
  have k : holes true gs R ⊆ holes true gs Q := by
    intro p m
    obtain ⟨b,c,d⟩ := (holeMem r).mp m
    exact (holeMem q).mpr ⟨s b,s c,d⟩
  exact Nat.le_trans (Lane.forced wf fr R a r) (subLen ((orderND r r).filter _) k)

theorem loadedCost (wf : wellFormed gs) (fr : Fresh gs) :
    Lane.lostPairs (Lane.loaded true gs).length ≤ (holes true gs (close gs)).length :=
  partHoles wf fr ((aND fr).filter _) ((aND fr).filter _) (loadedShort gs) (List.Subset.refl _)

theorem isolated (wf : wellFormed gs) (fr : Fresh gs) (sat : 4 ≤ (Lane.loaded true gs).length)
    (m : x ∈ close gs) (no : ∀ v ∈ close gs, v ≠ x → ¬ Five.Link true gs x v) :
    2*(close gs).length ≤ (holes true gs (close gs)).length := by
  let R := (Lane.loaded true gs).erase x
  let S := (close gs).erase x
  have n : (close gs).Nodup := (aND fr).filter _
  have d : (Lane.loaded true gs).Nodup := (aND fr).filter _
  have l : 3 ≤ R.length := by
    unfold R
    by_cases i : x ∈ Lane.loaded true gs
    · rw [List.length_erase_of_mem i];omega
    rw [List.erase_of_not_mem i];omega
  have r : R ⊆ S := fun y i => (List.mem_erase_of_ne
    (show y ≠ x from fun e => d.not_mem_erase (e ▸ i))).mpr
    (loadedShort gs (List.mem_of_mem_erase i))
  have k := partHoles wf fr (d.erase x) (n.erase x) r (fun _ i => List.mem_of_mem_erase i)
  have v : 2 ≤ Lane.lostPairs R.length :=
    Nat.mul_le_mul (show 2 ≤ R.length-1 by omega) (show 1 ≤ R.length-2 by omega)
  have u := Dense.remove (gs:=gs) (t:=true) n m (n.erase x)
    (fun _ i => List.mem_of_mem_erase i) n.not_mem_erase
    (fun _ i => no _ (List.mem_of_mem_erase i) (fun e => n.not_mem_erase (e ▸ i)))
  rw [List.length_erase_of_mem m] at u
  change Lane.lostPairs R.length ≤ (holes true gs ((close gs).erase x)).length at k
  omega

theorem noPath (nx : Near x 4) (ny : Near y 4) (nw : Near w 4) (nv : Near v 4)
    (k : Near (x ^^^ y) 4) (d : debt x y ≠ 0)
    (r : Five.Link true gs x w) (t : Five.Link true gs y v)
    (m : Five.Link true gs w v) : False := by
  have a := linked (Or.inr r)
  have e : (x ^^^ w) ^^^ (x ^^^ y) = w ^^^ y := by bv_decide
  have b : Near (w ^^^ y) 4 := by
    rw [show w ^^^ y = (w ^^^ v) ^^^ (y ^^^ v) by bv_decide]
    exact (linked (.inr m)).add (linked (.inr t))
  have c := smallLaw nx nw a (by decide) (by decide) (by decide) (by decide) rfl
  have u := smallLaw a k b (by decide) (by decide) (by decide) (by decide) e
  apply noCommon nw ny nv _ (.inr m) (.inr t)
  rw [debt,← u,← c]
  unfold debt at d;bv_decide

theorem pathCost (wf : wellFormed gs) (fr : Fresh gs) (sat : 4 ≤ (Lane.loaded true gs).length)
    (a : x ∈ close gs) (c : y ∈ close gs) (k : Near (x ^^^ y) 4) (d : debt x y ≠ 0) :
    2*(close gs).length ≤ (holes true gs (close gs)).length := by
  have nx := shortInfo x a
  have ny := shortInfo y c
  have off : ¬ (x = y ∨ Five.Link true gs x y) := fun r => noPair nx ny d (linked r)
  by_cases l : ∃ w ∈ close gs, w ≠ x ∧ Five.Link true gs x w
  case neg => exact isolated wf fr sat a (fun w i e v => l ⟨w,i,e,v⟩)
  by_cases r : ∃ v ∈ close gs, v ≠ y ∧ Five.Link true gs y v
  case neg => exact isolated wf fr sat c (fun v i e w => r ⟨v,i,e,w⟩)
  obtain ⟨w,m,wx,p⟩ := l
  obtain ⟨v,j,vy,q⟩ := r
  have nw := shortInfo _ m
  have nv := shortInfo _ j
  have wy : w ≠ y := fun e => off (.inr (e ▸ p))
  have wv : w ≠ v := fun e => noCommon nx ny nv d (.inr (e ▸ p)) (.inr q)
  have n : (close gs).Nodup := (aND fr).filter _
  have cut := Dense.remove (gs:=gs) (t:=true) (W:=[y,v]) n m (by simp [vy.symm])
    (by simp [c,j]) (by simp [wy,wv]) (by
      intro z i t
      simp only [List.mem_cons,List.not_mem_nil,or_false] at i
      rcases i with rfl|rfl
      · exact noCommon nx ny nw d (.inr p) (.inr t.sym)
      exact noPath nx ny nw nv k d p q t)
  have u := (List.mem_erase_of_ne wx.symm).mpr a
  have b := (List.mem_erase_of_ne wy.symm).mpr c
  have cost := cutSize (gs:=gs) (A:=[x]) (B:=[y]) (t:=1) (by simp) (by simp) rfl rfl
    (by simpa only [Off,List.forall_mem_singleton] using off) (n.erase w)
    (by simp [u]) (by simp [b]) (by
      intro z f x' g y' h
      rw [List.mem_singleton.mp g,List.mem_singleton.mp h]
      exact noCommon nx ny (shortInfo _ (List.mem_of_mem_erase f)) d)
  rw [List.length_erase_of_mem m] at cost
  simp only [List.length_cons,List.length_nil] at cut
  omega
end
#print axioms MC.Bridge.pathCost
end MC.Bridge
