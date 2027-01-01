import Closure
import Lower76
namespace MC.Dense
open MC.Short MC.Sharing MC.Reverse MC.Innovations
set_option maxHeartbeats 3000000
noncomputable section
open Classical
variable {t : Bool} {gs : List Gate} {h x y : Mask} {P : Edges}

def roots (V : Word) : Edges := V.tail.map fun y => (V.headD 0,y)
def stars (t : Bool) (gs : List Gate) : Edges :=
  (helpers t gs).flatMap fun h => if rCount t gs h = 0 then roots (missLinks t gs h) else []
def budget (r u : Nat) : Int := if r = 0 then ((u-1 : Nat) : Int) else 0

theorem starSize (t : Bool) (gs : List Gate) :
    ((stars t gs).length : Int) = stat t gs budget := by
  unfold stars stat
  generalize helpers t gs = H
  induction H with
  | nil => rfl
  | cons h H ih =>
    rw [total_cons,List.flatMap_cons,List.length_append,Int.natCast_add,ih]
    simp only [budget,roots,uCount]
    split <;> simp

theorem isShort (mx : x ∈ missLinks t gs h) (my : y ∈ missLinks t gs h) :
    short t x y := by
  obtain ⟨_,a,ma,_,_,p⟩ := linkMem.mp mx
  obtain ⟨_,b,mb,_,_,q⟩ := linkMem.mp my
  have l := eqn_xor p
  have r := eqn_xor q
  unfold short
  rw [show x ^^^ y = a ^^^ b by bv_decide]
  exact in_pairs ma mb

theorem rooted (v : ∀ p ∈ stars t gs, Closure t gs P p.1 p.2) : Generates t gs P := by
  intro h m z x mx y my ne
  let V := missLinks t gs h
  have eq : V ≠ [] := List.ne_nil_of_mem mx
  have e : V.headD 0 ∈ V := by
    obtain ⟨a,L,k⟩ := List.exists_cons_of_ne_nil eq
    simp [k]
  have a (b : Mask) (i : b ∈ V) (n : b ≠ V.headD 0) : Closure t gs P (V.headD 0) b := by
    have l : b ∈ V.tail := by
      obtain ⟨a,L,k⟩ := List.exists_cons_of_ne_nil eq
      simp [k] at i n ⊢
      exact i.resolve_left n
    have k : (V.headD 0,b) ∈ roots V := List.mem_map.mpr ⟨b,l,rfl⟩
    exact v (V.headD 0,b) (List.mem_flatMap.mpr ⟨h,m,by rw [if_pos z];exact k⟩)
  by_cases p : x = V.headD 0
  · rw [p];exact a _ my (fun f => ne (p.trans f.symm))
  by_cases q : y = V.headD 0
  · rw [q];exact (a _ mx p).sym
  exact .triangle (a _ mx p).sym (a _ my q) (isShort mx e) (isShort e my) (isShort mx my)

theorem starGen (t : Bool) (gs : List Gate) : Generates t gs (stars t gs) :=
  rooted fun _ i => .pay i

theorem transposeCost (ok : Run true gs) :
    3 ≤ Y gs + HH true gs + stat true gs budget := by
  rw [← starSize];exact transposeBound ok (starGen _ _)

theorem blocked (ok : Run true gs) (u : Y gs + HH true gs + P.length < 3) :
    ∃ h ∈ helpers true gs, rCount true gs h = 0 ∧
      ∃ x ∈ missLinks true gs h, ∃ y ∈ missLinks true gs h, x ≠ y ∧ ¬ Closure true gs P x y := by
  apply Classical.byContradiction
  intro no
  apply Int.not_lt_of_ge (transposeBound ok (P:=P) ?_) u
  intro h mh z x mx y my n
  exact Classical.byContradiction fun w => no ⟨h,mh,z,x,mx,y,my,n,w⟩

/-- Every sub-88 candidate gives a shortest pair. For every seed set on the
transpose side with insufficient budget, some unanchored pair stays outside
the triangle closure. The forward side has its own color-space constraint. -/
theorem below88 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Stable F T e a ∧ 76 ≤ F.length ∧ F.length ≤ gs.length ∧
    (Matching.singles false F).length + (Matching.singles true T).length = 64 ∧
    Matching.Separated false F ∧ Matching.Separated true T ∧
    3 ≤ Y T + HH true T + stat true T budget ∧
    (∀ P : Edges, Y T + HH true T + P.length < 3 →
      ∃ h ∈ helpers true T, rCount true T h = 0 ∧
        ∃ x ∈ missLinks true T h, ∃ y ∈ missLinks true T h, x ≠ y ∧ ¬ Closure true T P x y) ∧
    (∀ (P : Edges) (B : Word), Generates false F P → sums (bills false F) ⊆ sums B →
      8 ≤ Y F + HH false F + B.length + P.length) := by
  obtain ⟨F,T,e,a,h,_,k,_,_,m,i,j,_⟩ := Matching.below88 hc n
  have cf : Computes F := ⟨h.forward.1,fun _ g => h.forward.2 (List.mem_append.mpr (.inr g))⟩
  exact ⟨F,T,e,a,h,unrestricted76 cf,k,m,i,j,transposeCost h.dual,
    fun _ l => blocked h.dual l,fun _ _ v s => bound h.forward s v⟩
end
#print axioms MC.Dense.below88
end MC.Dense
