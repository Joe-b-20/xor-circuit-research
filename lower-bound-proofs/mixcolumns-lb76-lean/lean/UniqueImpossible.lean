import PortDepend
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
open MC.Innovations (sums)
variable {M : Mask} {a b c : Gate}

theorem notUnique (p : Timely F) (w : Window B M)
    (reach : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x)
    (u : uniquePayment F B M a)
    (portLocal : ∀ y, port F B y → y &&& M = y) : False := by
  have all := propagate (D:=fun x => x &&& M = x) ⟨p.valid.ok,p.shortest⟩ B
    portLocal (by intro a b s t;bv_decide)
  have u0 := u
  obtain ⟨i,r,b,f,t,l⟩ := reach
  have run (z) (d : Leads F x z) (e : path F i z)
      (u : z ∈ stage F ∨ z &&& M = z) : x ∈ stage F ∨ x &&& M = x := by
    induction d with
    | here => exact u
    | @via y g l m a ih =>
      apply ih (Routes.pathParent m a e)
      by_cases v : val g ∈ stage F
      · obtain ⟨j,k⟩ := (stageInfo p.valid.fr).2.2.2.1 _ m v
        left;rcases a with rfl|rfl
        · exact j
        exact k
      have step : g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 := by
        by_cases z : reaches F (complement B) (val g)
        · exact uniqueClosed p w u0 m
            (acrossIff.mpr ⟨v,⟨i,r,b,e⟩,z⟩) (u.resolve_left v)
        have h : g ∈ remnant F B := List.mem_filter.mpr ⟨m,by
          change (!decide (val g ∈ stage F ∨ reaches F (complement B) (val g))) = true
          simp [v,z]⟩
        exact all _ h
      right;rcases a with rfl|rfl
      · exact step.1
      exact step.2
  exact bad ((run f l ⟨f,t,.here⟩ (.inr (w.outputs _ ⟨i,r,b,t⟩))).resolve_left n)

/-- All nonlocal ports would have to form a pair of dependent carriers
    whose XOR is unavailable in the free input set. -/
theorem isolatedPorts (p : Least F) (w : Window B M) (er : (erased F B M).length = 0)
    (closed : ∀ g ∈ carriers F B M, ext M g ∈ sums (otherParts F B M g) →
      ∀ h ∈ carriers F B M, ext M h ∈ sums (otherParts F B M h) →
        val h ^^^ val g ∈ free F B) : ∀ y, port F B y → y &&& M = y := by
  intro y v
  apply Classical.byContradiction;intro bad
  obtain ⟨t,mt,yt⟩ := missingBit bad
  obtain ⟨z,h,zt,k⟩ := toggleBlocker ⟨p.valid.ok,p.shortest⟩ w v t mt yt
  have o : z &&& M ≠ z := by
    intro u;have := congrArg (fun x : Mask => x.getLsbD t) u
    simp [zt,mt] at this
  obtain ⟨g,gm,gy,gd⟩ := portDependent p w er v bad
  obtain ⟨j,jm,jz,jd⟩ := portDependent p w er h o
  apply k
  rw [←jz,←gy]
  exact closed _ gm gd _ jm jd

theorem pairPorts (p : Least F) (w : Window B M) (er : (erased F B M).length = 0)
    (fr : val a ^^^ val b ∈ free F B)
    (iso : ∀ g ∈ carriers F B M, g ≠ a → g ≠ b →
      ext M g ∉ sums (otherParts F B M g)) : ∀ y, port F B y → y &&& M = y := by
  apply isolatedPorts p w er
  have cover (j) (m : j ∈ carriers F B M) (s : ext M j ∈ sums (otherParts F B M j)) :
      val j = val a ∨ val j = val b := by
    by_cases k : j=a
    · simp [k]
    by_cases l : j=b
    · simp [l]
    exact False.elim (iso j m k l s)
  have zero : 0#32 ∈ free F B := by simp [free]
  have ba : val b ^^^ val a ∈ free F B := by rw [BitVec.xor_comm];exact fr
  intro g gm gd h hm hd
  rcases cover h hm hd with i|i <;> rcases cover g gm gd with j|j <;> rw [i,j] <;>
    simp [zero,fr,ba]

theorem triplePorts (p : Least F) (w : Window B M) (er : (erased F B M).length = 0)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (E : val c = val a ^^^ val b)
    (iso : ∀ g ∈ carriers F B M, g ≠ a → g ≠ b → g ≠ c →
      ext M g ∉ sums (otherParts F B M g)) : ∀ y, port F B y → y &&& M = y := by
  apply isolatedPorts p w er
  have cover (j) (m : j ∈ carriers F B M) (s : ext M j ∈ sums (otherParts F B M j)) :
      val j = val a ∨ val j = val b ∨ val j = val c := by
    by_cases k : j=a
    · simp [k]
    by_cases l : j=b
    · simp [l]
    by_cases u : j=c
    · simp [u]
    exact False.elim (iso j m k l u s)
  have fa := freePeer (mx ma).1 (mx ma).2.1
  have fb := freePeer (mx mb).1 (mx mb).2.1
  have fd := freePeer (mx mc).1 (mx mc).2.1
  have zero : 0#32 ∈ free F B := by simp [free]
  have ab : val a ^^^ val b = val c := E.symm
  have ba : val b ^^^ val a = val c := by bv_decide
  have ad : val a ^^^ val c = val b := by bv_decide
  have bd : val b ^^^ val c = val a := by bv_decide
  have da : val c ^^^ val a = val b := by bv_decide
  have db : val c ^^^ val b = val a := by bv_decide
  intro g gm gd h hm hd
  rcases cover h hm hd with i|i|i <;> rcases cover g gm gd with j|j|j <;> rw [i,j] <;>
    simp [ab,ba,ad,bd,da,db,zero,fa,fb,fd]

#print axioms notUnique
#print axioms pairPorts
#print axioms triplePorts
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
