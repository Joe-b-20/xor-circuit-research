import TransposeColors
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations MC.Lane
set_option maxHeartbeats 2400000
noncomputable section
variable {t : Bool} {gs : List Gate} {h x y z : Mask} {L B : Word}

abbrev Edges := List (Mask × Mask)
def diff (t : Bool) (gs : List Gate) (x y : Mask) :=
  paint t gs x ^^^ paint t gs y ^^^ ink t (x ^^^ y)
def short (t : Bool) (x y : Mask) := x ^^^ y ∈ pairs (core t)
def extra (t : Bool) (gs : List Gate) (P : Edges) :=
  P.map fun e => diff t gs e.1 e.2

/-- Paid edges can be anywhere. An anchor is free, as is the third edge
of a triangle whose three differences are boundary pairs. -/
inductive Closure (t : Bool) (gs : List Gate) (P : Edges) : Mask → Mask → Prop where
  | pay {x y} : (x,y) ∈ P → Closure t gs P x y
  | known {x y} : diff t gs x y ∈ sums (bills t gs) → Closure t gs P x y
  | base {h x y} : h ∈ anchors t gs → x ∈ missLinks t gs h → y ∈ missLinks t gs h →
      Closure t gs P x y
  | sym {x y} : Closure t gs P x y → Closure t gs P y x
  | triangle {x y z} : Closure t gs P x z → Closure t gs P z y →
      short t x z → short t z y → short t x y → Closure t gs P x y

theorem edgeRule (mx : x ∈ missLinks t gs h) (my : y ∈ missLinks t gs h) :
    diff t gs x y = request t gs h x ^^^ request t gs h y := by
  obtain ⟨_,a,ma,_,_,p⟩ := linkMem.mp mx
  obtain ⟨_,b,mb,_,_,q⟩ := linkMem.mp my
  have u := eqn_xor (p.trans (.swap _ _ _))
  have v := eqn_xor (q.trans (.swap _ _ _))
  have law : ink t (x ^^^ y) = ink t a ^^^ ink t b := by
    rw [show x ^^^ y = a ^^^ b by bv_decide]
    simp only [ink,((facts t).2.2.2.2 _ ma).1 _ mb,projAdd]
  simp only [diff,request,← u,← v,law]
  bv_decide

theorem closeRule (a : short t x z) (b : short t z y) (c : short t x y) :
    diff t gs x y = diff t gs x z ^^^ diff t gs z y := by
  have k : ink t (x ^^^ y) = ink t (x ^^^ z) ^^^ ink t (z ^^^ y) := by
    unfold ink
    rw [← projAdd,pair_law a b c (by bv_decide)]
  unfold diff;rw [k];bv_decide

variable {P : Edges}
theorem derive (sub : sums (bills t gs) ⊆ sums B) (i : Closure t gs P x y) :
    diff t gs x y ∈ sums (B ++ extra t gs P) := by
  induction i with
  | @pay a b m =>
    exact appR _ _ (memberSum (List.mem_map.mpr ⟨(a,b),m,rfl⟩))
  | known k => exact appL _ _ (sub k)
  | @base j a b i ma mb =>
    rw [edgeRule ma mb,show request t gs j a ^^^ request t gs j b =
      (ink t j ^^^ request t gs j a) ^^^ (ink t j ^^^ request t gs j b) by bv_decide]
    exact appL _ _ (sub (add (anchor i ma) (anchor i mb)))
  | @sym a b _ ih =>
    rw [show diff t gs b a = diff t gs a b by
      unfold diff;rw [BitVec.xor_comm b a,BitVec.xor_comm (paint t gs b)]]
    exact ih
  | triangle _ _ a b c p q =>
    rw [closeRule a b c];exact add p q

def Generates (t : Bool) (gs : List Gate) (P : Edges) :=
  ∀ h ∈ helpers t gs, rCount t gs h = 0 →
    ∀ x ∈ missLinks t gs h, ∀ y ∈ missLinks t gs h, x ≠ y → Closure t gs P x y

/-- No size, minimality, degree, or depth assumption. Any way to generate
the required links must leave enough independent output colors. -/
theorem bound (ok : Run t gs) (sub : sums (bills t gs) ⊆ sums B) (gen : Generates t gs P) :
    (needBits t : Int) ≤ Y gs + HH t gs + B.length + P.length := by
  have p : ∀ h ∈ helpers t gs, rCount t gs h = 0 → Covers t gs (B ++ extra t gs P) h := by
    intro j mj z
    by_cases a : missLinks t gs j = []
    · exact ⟨0,by simp [a]⟩
    obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil _ a
    refine ⟨request t gs j x,?_⟩
    intro y my
    by_cases e : x = y
    · rw [e,BitVec.xor_self];exact zero _
    rw [← edgeRule mx my]
    exact derive sub (gen _ mj z _ mx _ my e)
  have k := size ok (fun _ i => appL _ _ (sub i)) p
  rw [List.length_append,extra,List.length_map] at k
  omega

theorem transposeBound (ok : Run true gs) (gen : Generates true gs P) :
    3 ≤ Y gs + HH true gs + P.length := by
  have := bound ok (transposed gs) gen
  simp only [needBits,if_true,List.length_cons,List.length_nil] at this
  omega
end
#print axioms MC.Dense.bound
#print axioms MC.Dense.transposeBound
end MC.Dense
