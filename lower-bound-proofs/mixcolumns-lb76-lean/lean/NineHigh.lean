import Seven34
import FeedAny

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Triple (act quiet)
open TwoGap.Shear (odd)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F : List Gate}

/-- The eight inactive input and output keys on stripe seven have odd
    parity. A single nonzero even label gives a ninth distinct key. -/
theorem oneEven33 (p : Valid F) {x : Mask} (m : x ∈ wires F) (a : ¬act x)
    (n : nib 7 x ≠ 0) (e : odd x = false) : 33 + over F ≤ (F.filter charged).length := by
  let S : Word := [MC.unit 7,MC.unit 15,MC.unit 23,MC.unit 31,row 7,row 15,row 23,row 31]
  have check : S.all (fun w => decide ((w ∈ inputs ∨ w ∈ outputs) ∧ ¬act w ∧
      odd w ∧ ¬quiet w)) := by unfold S; native_decide
  have tab (y : Mask) (k : y ∈ S.map key) :
      y ∈ (base F).map key ∧ ¬act y ∧ odd y := by
    obtain ⟨z,j,rfl⟩ := List.mem_map.mp k
    obtain ⟨v,s,o,q⟩ := of_decide_eq_true (List.all_eq_true.mp check _ j)
    have h : z ∈ wires F :=
      v.elim (fun u => List.mem_append_right _ u) (fun u => p.ok.2 _ u)
    rw [actKey,oddKey]
    exact ⟨rootOfVisible p.ok h q,s,o⟩
  have miss : key x ∉ S.map key := by
    intro k
    have := (tab _ k).2.2
    simp [oddKey,e] at this
  have vis : ¬quiet x := by
    intro q
    apply n
    rw [←(TwoGap.Shear.keyNibs x).2.2,(keyZero x).mp q]
    rfl
  apply inactive33 p (key x :: S.map key) (by rw [List.length_cons,List.length_map];decide)
  · exact List.nodup_cons.mpr ⟨miss,by unfold S; native_decide⟩
  · exact List.cons_subset.mpr ⟨rootOfVisible p.ok m vis,fun _ k => (tab _ k).1⟩
  intro y h
  rcases List.mem_cons.mp h with rfl|k
  · rwa [actKey]
  exact (tab _ k).2.1

/-- Keep the nonzero witness through removal of duplicate and zero gates.
    Counting distinct keys transfers the charge to the submitted circuit. -/
theorem anyEven33 (p : Computes F) {x : Mask} (m : x ∈ wires F) (a : ¬act x)
    (n : nib 7 x ≠ 0) (e : odd x = false) : 33 + over F ≤ (F.filter charged).length := by
  have run : containsAll (0 :: inputs) F :=
    Ripple.fromInputs p.1 (fun _ u => List.mem_cons_of_mem _ u)
  obtain ⟨G,w,fr,_,s,kept⟩ := Core.discardZero run
  have keep {y : Mask} (u : y ∈ wires F) (z : y ≠ 0) : y ∈ wires G :=
    kept _ (List.mem_append.mpr ((List.mem_append.mp u).imp_right (List.mem_cons_of_mem _))) z
  have v : Valid G := ⟨⟨w,fun y u => keep (p.2 _ u)
    (fun h => (show (0 : Mask) ∉ outputs by native_decide) (h ▸ u))⟩,fr⟩
  have := oneEven33 v (keep m (fun h => n (by rw [h];rfl))) a n e
  have := distinctSub s
  omega

end MC.Cut.Strip.Fold.Triad.Exterior
