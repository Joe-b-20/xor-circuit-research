import BridgeBoxes
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Distance MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 3800000
variable {gs : List Gate} {h i j k x y e : Mask}

def Source (gs : List Gate) (h i : Mask) :=
  ∃ e ∈ far gs, At gs e h ∧ At gs e i ∧ debt h i ≠ 0

theorem Source.info (p : Source gs h i) : h ∈ shadow gs ∧ i ∈ shadow gs ∧
    Near (h ^^^ i) 2 ∧ debt h i ≠ 0 ∧ h ≠ i ∧ Apart gs h i := by
  obtain ⟨e,_,a,c,d⟩ := p
  obtain ⟨n,m⟩ := requestPair a c
  refine ⟨a.1,c.1,n,d,?_,apart (n.le (by decide)) d⟩
  rintro rfl
  rw [BitVec.xor_self] at m
  exact d m.symm

def Root (gs : List Gate) (f : Mask → Mask) :=
  ∀ e ∈ far gs, (∃ h, At gs e h) → At gs e (f e)
def AtRoot (gs : List Gate) (f : Mask → Mask) (h i : Mask) :=
  ∃ e ∈ far gs, h = f e ∧ At gs e h ∧ At gs e i ∧ debt h i ≠ 0

theorem AtRoot.src {f} (p : AtRoot gs f h i) : Source gs h i := by
  obtain ⟨e,m,_,w⟩ := p;exact ⟨e,m,w⟩

theorem two (ok : Run true gs) (low : b gs ≤ 1) {f} (r : Root gs f) :
    ∃ h i j k, AtRoot gs f h i ∧ AtRoot gs f j k ∧ debt h i ≠ debt j k := by
  have other (x : Mask) : ∃ h i, AtRoot gs f h i ∧ debt h i ≠ x := by
    apply Classical.byContradiction;intro no
    have s (e) (m : e ∈ far gs) (i) (a : At gs e i) :
        asks e (f e) ^^^ asks e i ∈ sums [x] := by
      have u := r e m ⟨i,a⟩
      rw [(requestPair u a).2]
      by_cases n : debt (f e) i = 0
      · rw [n];exact zero _
      have z : debt (f e) i = x := Classical.byContradiction
        (fun y => no ⟨_,_,⟨e,m,rfl,u,a,n⟩,y⟩)
      rw [z];exact memberSum (by simp)
    have k := funding (L:=[x]) ok (by
      intro e m h a i c
      rw [show asks e h ^^^ asks e i = (asks e (f e) ^^^ asks e h) ^^^
        (asks e (f e) ^^^ asks e i) by bv_decide]
      exact add (s e m h a) (s e m i c))
    simp only [List.length_cons,List.length_nil] at k
    omega
  obtain ⟨h,i,p,_⟩ := other 0
  obtain ⟨j,k,q,u⟩ := other (debt h i)
  exact ⟨h,i,j,k,p,q,u.symm⟩

theorem patchDebt (n : Near (h ^^^ i) 2) (p : x ∈ patch gs h) (q : y ∈ patch gs i) :
    debt x y = debt h i := by
  obtain ⟨_,a,ma,ha,ra⟩ := patchInfo p
  obtain ⟨_,c,mc,hc,rc⟩ := patchInfo q
  have ac := (atom ma).add (atom mc)
  have e : (a ^^^ c) ^^^ (h ^^^ i) = x ^^^ y := by bv_decide
  have xy : Near (x ^^^ y) 4 := e ▸ ac.add n
  have w := smallLaw (atom ma) (atom mc) ac (by decide) (by decide) (by decide) (by decide) rfl
  have k := smallLaw ac n xy (by decide) (by decide) (by decide) (by decide) e
  rw [debt,debt,ra,rc,← k,← w]
  bv_decide

theorem boxDebt (fr : Fresh gs) (s : Source gs h i) {p}
    (m : p ∈ box (patch gs h) (patch gs i)) : debt p.1 p.2 = debt h i := by
  have n := s.info.2.2.1
  rcases boxMem (patchND fr _) (patchND fr _) m with ⟨x,y⟩|⟨x,y⟩
  · exact patchDebt n x y
  rw [debtSym];exact patchDebt n y x

theorem distinctBoxes (fr : Fresh gs) (s : Source gs h i) (t : Source gs j k)
    (ne : debt h i ≠ debt j k) :
    2*((patch gs h).length*(patch gs i).length) +
      2*((patch gs j).length*(patch gs k).length) ≤ (gaps gs).length := by
  have a : Off gs (patch gs h) (patch gs i) := s.info.2.2.2.2.2
  have c : Off gs (patch gs j) (patch gs k) := t.info.2.2.2.2.2
  have n : (box (patch gs h) (patch gs i) ++ box (patch gs j) (patch gs k)).Nodup := by
    refine List.nodup_append.mpr ⟨boxND (patchND fr _) (patchND fr _) a,
      boxND (patchND fr _) (patchND fr _) c,?_⟩
    intro p u q v eq
    subst q
    exact ne ((boxDebt fr s u).symm.trans (boxDebt fr t v))
  rw [← boxSize a,← boxSize c,← List.length_append]
  apply subLen n
  intro p u
  rcases List.mem_append.mp u with m|m
  · exact boxSub fr (patchND fr _) (patchND fr _) (patchSub _ _) (patchSub _ _) a m
  exact boxSub fr (patchND fr _) (patchND fr _) (patchSub _ _) (patchSub _ _) c m

theorem forkToll (ok : Run true gs) (fr : Fresh gs) (a : Ample gs) (d : (far gs).length ≤ 2)
    (s : Source gs h i) (t : Source gs h j) (ne : debt h i ≠ debt h j) : Toll gs := by
  obtain ⟨p,q,u,_,hi,c⟩ := s.info
  obtain ⟨_,r,v,_,hj,l⟩ := t.info
  have e : (h ^^^ i) ^^^ (h ^^^ j) = i ^^^ j := by bv_decide
  have n : Near (i ^^^ j) 4 := e ▸ u.add v
  have w := smallLaw u v n (by decide) (by decide) (by decide) (by decide) e
  have nz : debt i j ≠ 0 := by
    rw [debt,← w];unfold debt at ne;bv_decide
  exact toll ok fr a d p q r hi hj (fun f => ne (congrArg _ f)) c l (apart n nz)

/-- The two independent differences may be forced to start at the
same helper if that helper sees both long labels. -/
theorem twoLabels (ok : Run true gs) (fr : Fresh gs) (a : Ample gs) (low : b gs ≤ 1)
    (d : (far gs).length ≤ 2) : Toll gs := by
  by_cases v : (far gs).length ≤ 1
  · exact fewLabels ok fr a (by omega)
  by_cases u : ∃ x ∈ shadow gs, (patch gs x).length < 2
  · obtain ⟨x,m,k⟩ := u
    obtain ⟨h,i,j,l,s,t,ne⟩ := two ok low (f:=fun _ => x) (fun e y _ => allLong fr a d m k e y)
    have hx : h = x := by obtain ⟨_,_,r,_⟩ := s;exact r
    have jx : j = x := by obtain ⟨_,_,r,_⟩ := t;exact r
    subst h;subst j
    exact forkToll ok fr a d s.src t.src ne
  let f := fun e => if w : ∃ h, At gs e h then w.choose else 0
  have r : Root gs f := by
    intro e _ w
    dsimp only [f];rw [dif_pos w];exact w.choose_spec
  obtain ⟨h,i,j,k,s,t,ne⟩ := two ok low r
  have z (x) (m : x ∈ shadow gs) : 2 ≤ (patch gs x).length :=
    Nat.le_of_not_gt (fun l => u ⟨x,m,l⟩)
  have := Nat.mul_le_mul (z _ s.src.info.1) (z _ s.src.info.2.1)
  have := Nat.mul_le_mul (z _ t.src.info.1) (z _ t.src.info.2.1)
  have := distinctBoxes fr s.src t.src ne
  exact ⟨by omega,by omega⟩
end
#print axioms MC.Bridge.twoLabels
end MC.Bridge
