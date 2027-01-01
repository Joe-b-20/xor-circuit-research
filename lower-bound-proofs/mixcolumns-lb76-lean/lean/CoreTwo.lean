import CoreBudget
import CoreRays
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 5000000
noncomputable section
open Classical
variable {gs : List Gate} {h i j x y z v w u : Mask}

theorem zeroRay (s : Stage gs) (m : x ∈ missLinks true gs h) : Ray h 0 x := by
  obtain ⟨a,b,mb,_,_,p⟩ := linkMem.mp m
  have n := atShort s.p _ a
  have d := eqn_xor p
  have l : h ^^^ x = b := by bv_decide
  have t := smallLaw (atom mb) n (show Near h 5 from d.symm ▸ (atom mb).add n)
    (by decide) (by decide) (by decide) (by decide) d.symm
  refine ⟨l.symm ▸ (atom mb).le (by decide),?_⟩
  rw [debt,l,t.symm,BitVec.xor_self];rfl

theorem noThree (s : Stage gs) (a : Spoke gs h v) (b : Spoke gs h w) (c : Spoke gs h u)
    (e : v ≠ w) (f : v ≠ u) (k : w ≠ u) : False := by
  obtain ⟨x,m,p⟩ := a.arm
  obtain ⟨y,n,q⟩ := b.arm
  obtain ⟨z,o,r⟩ := c.arm
  have xy := diffRay p q e
  have xz := diffRay p r f
  have yz := diffRay q r k
  have l := rayExtras (gs:=gs) (aND s.c.fr) (atShort s.p) m n o xy xz yz
    (W:=missLinks true gs h) ((aND s.c.fr).filter _) (fun _ l => (linkMem.mp l).1)
    (fun _ l => ⟨diffRay (zeroRay s l) p (Ne.symm a.nz),
      diffRay (zeroRay s l) q (Ne.symm b.nz),diffRay (zeroRay s l) r (Ne.symm c.nz)⟩)
  obtain ⟨i,j⟩ := threeRays s m n o xy xz yz
  have cost := (bounds s).one (List.length_pos_of_mem a.mem) i j
  have pay := fee a.mem
  unfold shortfall uCount at pay
  unfold gaps at cost
  omega

theorem doubleSize (a : h ∈ shadow gs) (b : i ∈ shadow gs) (d : h ≠ i) :
    2 ≤ (shadow gs).length := subLen (xs:=[h,i]) (by simp [d]) (by simp [a,b])

theorem exhaust (s : Stage gs) (a : h ∈ shadow gs) (b : i ∈ shadow gs) (d : h ≠ i)
    (m : j ∈ shadow gs) : j = h ∨ j = i := by
  apply Classical.byContradiction;intro n
  have e : j ≠ h := fun t => n (Or.inl t)
  have f : j ≠ i := fun t => n (Or.inr t)
  have p : 3 ≤ (shadow gs).length := subLen (xs:=[j,h,i]) (by simp [e,f,d]) (by simp [a,b,m])
  have := (bounds s).helpers
  omega

theorem pairFee (s : Stage gs) (a : h ∈ shadow gs) (b : i ∈ shadow gs) (d : h ≠ i) :
    loss gs = shortfall gs h + shortfall gs i := by
  have size : (shadow gs).length = 2 := Nat.le_antisymm (bounds s).helpers (doubleSize a b d)
  rw [lossEq]
  generalize shadow gs = L at size a b ⊢
  match L with
  | [x,y] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at a b
    rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> first | contradiction | simp [Int.add_comm]
  | [] | [_] | _::_::_::_ => simp at size

theorem noDouble (s : Stage gs) (a : Spoke gs h v) (b : Spoke gs h w)
    (d : v ≠ w) (big : 2 ≤ (shadow gs).length) : False := by
  obtain ⟨x,m,p⟩ := a.arm
  obtain ⟨y,n,q⟩ := b.arm
  have k := diffRay p q d
  obtain ⟨i,j⟩ := twoRays s m n k
  have t := (bounds s).two big i j
  obtain ⟨z,r⟩ := List.exists_mem_of_length_pos (pos a.mem t.1)
  obtain ⟨_,lo⟩ := threeRays s m n (linkMem.mp r).1 k
    (diffRay p (zeroRay s r) a.nz) (diffRay q (zeroRay s r) b.nz)
  omega

theorem needJoint (s : Stage gs) : ∃ h i v, Joint gs h i v := by
  apply Classical.byContradiction;intro no
  have get {g} (m : g ∈ gs) (n : chargeOf g ≠ 0) : ∃ h, Spoke gs h (chargeOf g) :=
    (classify s m n).resolve_right (fun ⟨h,i,p⟩ => no ⟨h,i,_,p⟩)
  obtain ⟨x,a,nx,_⟩ := freshCharge s.c.ok [] (by simp)
  obtain ⟨y,b,ny,t⟩ := freshCharge s.c.ok [chargeOf x] (by simp)
  obtain ⟨z,c,nz,l⟩ := freshCharge s.c.ok [chargeOf x,chargeOf y] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at t l
  obtain ⟨h,m⟩ := get a nx
  obtain ⟨i,n⟩ := get b ny
  obtain ⟨j,o⟩ := get c nz
  by_cases d : h = i
  · subst i
    by_cases e : h = j
    · subst j;exact noThree s o n m l.2 l.1 t
    exact noDouble s n m t (doubleSize m.mem o.mem e)
  have r := doubleSize m.mem n.mem d
  rcases exhaust s m.mem n.mem d o.mem with rfl|rfl
  · exact noDouble s o m l.1 r
  exact noDouble s o n l.2 r

theorem uniqueJoint (s : Stage gs) (a : Joint gs h i v) (b : Joint gs x y w) : v = w := by
  obtain ⟨_,_,_,_,r⟩ := a.line
  obtain ⟨_,_,_,_,t⟩ := b.line
  have d := b.ne
  rw [← r,← t]
  rcases exhaust s a.left a.right a.ne b.left with rfl|rfl <;>
    rcases exhaust s a.left a.right a.ne b.right with t|t <;> subst_vars
  · contradiction
  · rfl
  · exact debtSym _ _
  contradiction

theorem bothSpokes (s : Stage gs) (a : Joint gs h i v) :
    ∃ w u, Spoke gs h w ∧ Spoke gs i u ∧ w ≠ v ∧ u ≠ v ∧ w ≠ u := by
  have get {g} (m : g ∈ gs) (n : chargeOf g ≠ 0) (k : chargeOf g ≠ v) :
      Spoke gs h (chargeOf g) ∨ Spoke gs i (chargeOf g) := by
    obtain ⟨j,t⟩ := (classify s m n).resolve_right (fun ⟨_,_,r⟩ => k (uniqueJoint s r a))
    rcases exhaust s a.left a.right a.ne t.mem with rfl|rfl
    · exact .inl t
    exact .inr t
  obtain ⟨x,m,n,d⟩ := freshCharge s.c.ok [v] (by simp)
  obtain ⟨y,p,q,e⟩ := freshCharge s.c.ok [v,chargeOf x] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at d e
  have r := doubleSize a.left a.right a.ne
  rcases get m n d with b|b <;> rcases get p q e.1 with c|c
  · exact (noDouble s c b e.2 r).elim
  · exact ⟨_,_,b,c,d,e.1,Ne.symm e.2⟩
  · exact ⟨_,_,c,b,e.1,d,e.2⟩
  exact (noDouble s c b e.2 r).elim
end
#print axioms MC.Island.bothSpokes
end MC.Island
