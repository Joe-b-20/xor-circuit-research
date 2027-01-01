import CoreTwo
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 5100000
noncomputable section
open Classical
variable {gs : List Gate} {h i x y z v w u e : Mask}

theorem patchEq (s : Stage gs) (h : Mask) : patch gs h = missLinks true gs h := by
  rw [patch,closeEq s];rfl

theorem spokeArm (s : Stage gs) (m : x ∈ patch gs h)
    (j : e ∈ absent true gs) (r : Ray h w e) : Arm x w e := by
  obtain ⟨nx,a,ma,l,q⟩ := patchInfo m
  have k : a ^^^ (h ^^^ e) = x ^^^ e := by bv_decide
  have near : Near (x ^^^ e) 4 := k ▸ (atom ma).add r.1
  have t := smallLaw (atom ma) r.1 near (by decide) (by decide) (by decide) (by decide) k
  refine ⟨atShort s.p _ j,near,?_⟩
  rw [← r.2,debt,debt,← t,q];bv_decide

theorem jointArm (d : Near (h ^^^ i) 2) (a : x ∈ patch gs h) (b : y ∈ patch gs i)
    (n : debt h i = v) : Arm x v y := by
  obtain ⟨_,c,mc,ec,_⟩ := patchInfo a
  obtain ⟨ny,f,mf,ef,_⟩ := patchInfo b
  have k : (c ^^^ f) ^^^ (h ^^^ i) = x ^^^ y := by bv_decide
  exact ⟨ny,k ▸ ((atom mc).add (atom mf)).add d,(patchDebt d a b).trans n⟩

theorem jointOff (k : ¬ Near i 3) (f : h ^^^ i = e) : Off gs (patch gs h) [e] := by
  intro x a y b t
  rw [List.mem_singleton.mp b] at t
  obtain ⟨_,c,mc,g,_⟩ := patchInfo a
  apply k
  rw [show i = c ^^^ (x ^^^ e) by bv_decide]
  exact (atom mc).add (linked t)

theorem crowded (s : Stage gs) (a : Joint gs h i v) (b : Spoke gs h w)
    (d : w ≠ v) (positive : 1 ≤ uCount true gs h) :
    let p := uCount true gs h
    let q := uCount true gs i
    2*(p*q + p + q) ≤ (gaps gs).length := by
  obtain ⟨e,me,oe,t,r⟩ := a.line
  have u : Near (h ^^^ i) 4 := t.symm ▸ s.p _ me oe
  have sep : Off gs (patch gs h) (patch gs i) :=
    Bridge.apart u (by rw [r];exact a.nz)
  have third : ∃ z ∈ absent true gs, Off gs (patch gs h) [z] ∧ Off gs (patch gs i) [z] := by
    by_cases k : Near e 2
    · obtain ⟨z,m,p⟩ := b.arm
      refine ⟨z,m,?_,?_⟩
      · intro x j y l
        rw [List.mem_singleton.mp l]
        have f := spokeArm s j m p
        exact fun t => noPair (patchInfo j).1 f.1 (by rw [f.2.2];exact b.nz) (linked t)
      intro y j f l
      rw [List.mem_singleton.mp l]
      obtain ⟨x,mx⟩ := List.exists_mem_of_length_pos positive
      rw [← patchEq s h] at mx
      exact crossArm (jointArm (t.symm ▸ k) mx j r) (spokeArm s mx m p) (Ne.symm d)
    exact ⟨e,Peak.unlisted me oe k,jointOff a.b t,jointOff a.a (by rw [BitVec.xor_comm,t])⟩
  obtain ⟨z,m,l,k⟩ := third
  have g := threeBoxes s.c.fr (patchND s.c.fr h) (patchND s.c.fr i) (C:=[z]) (by simp)
    (patchSub gs h) (patchSub gs i) (by simp [m]) sep l k
  simpa only [patchEq s,List.length_cons,List.length_nil,Nat.zero_add,Nat.mul_one,uCount] using g

theorem spokeSpread (s : Stage gs) (a : Spoke gs h v) (p : 1 ≤ uCount true gs h) :
    2 ≤ (absent true gs).length ∧ 2*(absent true gs).length ≤ (gaps gs).length+2 := by
  obtain ⟨x,m⟩ := List.exists_mem_of_length_pos p
  obtain ⟨y,j,k⟩ := a.arm
  exact twoRays s j (linkMem.mp m).1 (diffRay k (zeroRay s m) a.nz)

theorem impossible (s : Stage gs) : False := by
  obtain ⟨h,i,v,k⟩ := needJoint s
  obtain ⟨w,u,a,b,d,_,_⟩ := bothSpokes s k
  have big := doubleSize k.left k.right k.ne
  have bill := pairFee s k.left k.right k.ne
  unfold shortfall at bill
  have node : 1 ≤ (absent true gs).length := by
    obtain ⟨_,m,_⟩ := a.arm
    exact List.length_pos_of_mem m
  have t := (bounds s).few big node
  have m : 2 ≤ (absent true gs).length ∧
      2*(absent true gs).length ≤ (gaps gs).length+2 := by
    by_cases n : 1 ≤ uCount true gs h
    · exact spokeSpread s a n
    exact spokeSpread s b (by omega)
  obtain ⟨l,_,g,f⟩ := (bounds s).two big m.1 m.2
  have x := pos k.left l
  have y := pos k.right l
  have c := crowded s k a d x
  dsimp only at c
  by_cases r : 1 ≤ loss gs
  · specialize f r
    have z := Nat.mul_le_mul x y
    rcases (show 2 ≤ uCount true gs h ∨ 2 ≤ uCount true gs i by omega) with e|e
    · have := Nat.mul_le_mul e y;omega
    have := Nat.mul_le_mul x e;omega
  have t : 2 ≤ uCount true gs h := by omega
  have u : 2 ≤ uCount true gs i := by omega
  have := Nat.mul_le_mul t u
  omega

/-- At 97 occurrences at length 76, exactly one unrepresented label is long. -/
theorem oneFar (c : Top gs) (l : Least gs.length) : (far gs).length = 1 := by
  by_cases p : 1 ≤ (far gs).length
  · exact (onlyOne c (lowerThree c l) p).1
  exact (impossible ⟨c,l,allShort (by omega)⟩).elim
end
#print axioms MC.Island.oneFar
end MC.Island
