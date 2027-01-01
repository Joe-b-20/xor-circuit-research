import CutCharge
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 3000000
set_option maxRecDepth 7000

def blemish (I : Word) (j : Nat) := missingLabel (book j I)
theorem leftLimit (I : Word) :
    (positions.map (left8 I)).sum + (positions.map (blemish I)).sum ≤ 8*(total I+8) := by
  have r : (positions.map (left8 I)).sum =
      (positions.map fun i => fine false false (book i I) + fine false true (book i I)).sum :=
    rotate (fun i => fine false false (book i I)) (fun i => fine false true (book i I))
  rw [r,total,show 8 = positions.length from rfl] -- the factor is eight as well
  suffices ∀ s : List Nat,
      (s.map fun i => fine false false (book i I) + fine false true (book i I)).sum +
      (s.map (blemish I)).sum ≤ 8*((s.map fun i => bill i I).sum+s.length) from this positions
  intro s
  induction s with
  | nil => simp
  | cons i s ih =>
    have u : fine false false (book i I) + fine false true (book i I) + blemish I i ≤
        8*(bill i I+1) := fineSum _ false
    simp only [List.map_cons,List.sum_cons,List.length_cons];omega

theorem oneFlaw (I : Word) (R : Nat → Dict) :
    1 ≤ (positions.map (blemish I)).sum + (positions.map fun i => flaw I i (R i)).sum := by
  have d := square (book 7 I) (R 0) (book 0 I) (R 1)
  have u : 1 ≤ blemish I 7 + blemish I 0 + flaw I 0 (R 0) + flaw I 1 (R 1) := by
    unfold blemish flaw
    rw [show prev 0 = 7 by decide,show prev 1 = 0 by decide,
        show extra 1 = true by decide,if_pos rfl]
    omega
  rw [show positions = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega

theorem price90 (I : Word) (q d : Nat → Nat)
    (h : ∀ i ∈ positions, ∃ R, 8*(needed i+1) + flaw I i R + 8*d i ≤ left8 I i + 8*(q i+4)) :
    90 + (positions.map d).sum ≤ total I + (positions.map q).sum := by
  let R (i : Nat) := if p : i ∈ positions then Classical.choose (h i p) else 0
  have m (i) (p : i ∈ positions) :
      8*(needed i+1) + flaw I i (R i) + 8*d i ≤ left8 I i + 8*(q i+4) := by
    unfold R;rw [dif_pos p];exact Classical.choose_spec (h i p)
  have b (s : List Nat) (v : s ⊆ positions) :
      8*((s.map needed).sum + s.length) + (s.map fun i => flaw I i (R i)).sum +
      8*(s.map d).sum ≤ (s.map (left8 I)).sum + 8*((s.map q).sum + 4*s.length) := by
    induction s with
    | nil => simp
    | cons i s ih =>
      obtain ⟨a,c⟩ := List.cons_subset.mp v
      have f := m _ a
      have g := ih c
      simp only [List.map_cons,List.sum_cons,List.length_cons];omega
  have w := b positions (List.Subset.refl _)
  rw [show (positions.map needed).sum = 121 by native_decide,show positions.length = 8 by decide] at w
  have l := leftLimit I
  have t := oneFlaw I R
  omega

theorem pure90 {G : List Gate} {Q : Nat → List Gate}
    (wf : containsAll inputs G) (localG : ∀ x ∈ G.map val, Pure x)
    (ok : Supplies (wires G) Q) : 90 ≤ G.length + count Q := by
  have p : ∀ x ∈ wires G, Pure x := fun _ m => (List.mem_append.mp m).elim (localG _) (pureInputs _)
  have h := price90 (wires G) (fun i => (Q i).length) (fun _ => 0) (by
    intro i u
    obtain ⟨R,r⟩ := group8 u p (ok i u).1 (ok i u).2
    exact ⟨R,r⟩)
  have v := prefixCost wf localG
  unfold count;omega

theorem mixed90 {F T : List Gate} {U : Word} {tag : Gate → Mask}
    (p : Duality false F T U) (eq : U = F.map tag) :
    90 + discount (stage F) F tag ≤ F.length + spill (stage F) F tag := by
  obtain ⟨a,_,q,s,t⟩ := stageInfo p.fr
  have u := price90 (0::stage F) (portion (stage F) tag F) (saving (stage F) F tag) (by
    intro i m
    obtain ⟨Q,r,l,v⟩ := usable p eq a s m
    have b : ∀ x ∈ (0 : Mask)::stage F, Pure x := by
      intro x h;rcases List.mem_cons.mp h with rfl|y
      · exact fun j _ w => (w (nib0 j)).elim
      exact q _ y
    obtain ⟨R,c⟩ := group8 m b r l
    exact ⟨R,by omega⟩)
  have e : total (0::stage F) = total (stage F) := by
    unfold total;refine congrArg List.sum (List.map_congr_left ?_)
    intro j _
    change cost (flag (nib j 0) ||| book j (stage F)) = cost (book j (stage F))
    rw [show nib j 0 = 0 from nib0 j,show flag 0 = 0 by decide];simp
  rw [e] at u
  have v := tally (stage F) tag F
  unfold discount;omega
#print axioms MC.Cut.pure90
#print axioms MC.Cut.mixed90
end MC.Cut
