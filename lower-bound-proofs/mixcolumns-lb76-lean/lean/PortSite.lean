import PortClosed
import UnionTwin
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2100000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask} {i j : Nat}

def basisMask (t : Bool) (i : Nat) : Mask := (seed (project i) t).foldr (· ||| ·) 0

theorem data (t : Bool) : ∀ i ∈ List.range 8,
    (seed (project i) t).length + 4 = floorAt t i ∧ (target (project i) t).length = 4 ∧
    ((seed (project i) t).all fun x => (x &&& basisMask t i) == x) = true := by
  cases t <;> native_decide

def priceAt (t : Bool) (F : List Gate) (tag : Gate → Mask) (i : Nat) :=
  let C := project i
  (branchesAt C t F tag - 8) + 2 * losses C t F tag + excess C t F tag

theorem account (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8) :
    8 ≤ branchesAt (project i) t F tag ∧
    mass (!t) T (project i).lit = floorAt t i + priceAt t F tag i ∧
    priceAt t F tag i = tallyAt T i := by
  have u : 8 ≤ branchesAt (project i) t F tag := by
    have a := branches (project i) p eq (freshPatterns t r)
    rw [(matrix t i (List.mem_range.mpr r)).2.2.1] at a
    exact a
  have q := ledger (project i) p eq
  obtain ⟨a,b,_⟩ := matrix t i (List.mem_range.mpr r)
  have v := (stripePrice p r).2
  unfold priceAt tallyAt
  dsimp only
  omega

theorem low (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8)
    (s : mass (!t) T (project i).lit ≤ floorAt t i + 1) :
    Closed (project i) t F tag := by
  have a := (account p eq r).2.1
  unfold priceAt at a
  dsimp only at a
  exact closed _ p eq (by omega)

theorem localResult (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8)
    (s : mass (!t) T (project i).lit ≤ floorAt t i + 1)
    {g : Gate} (m : g ∈ F) (h : (project i).lit (tag g)) :
    val g &&& basisMask t i = val g :=
  localMask (low p eq r s).run _ (fun x m => beq_iff_eq.mp (List.all_eq_true.mp (data t i (List.mem_range.mpr r)).2.2 x m)) _
    (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,h⟩,rfl⟩)))

/-- Sharing a result outside the common input coordinates requires
at least two extra gates in at least one of the two responses. -/
theorem outside (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8) (u : j < 8)
    {g : Gate} (m : g ∈ F) (h : (project i).lit (tag g)) (k : (project j).lit (tag g))
    (o : val g &&& (basisMask t i &&& basisMask t j) ≠ val g) :
    floorAt t i + 2 ≤ mass (!t) T (project i).lit ∨
      floorAt t j + 2 ≤ mass (!t) T (project j).lit := by
  by_cases a : floorAt t i + 2 ≤ mass (!t) T (project i).lit
  · exact .inl a
  apply Or.inr
  apply Nat.le_of_not_gt
  intro n
  have e := localResult p eq r (by omega) m h
  have f := localResult p eq u (by omega) m k
  exact o (by rw [← BitVec.and_assoc,e,f])

theorem twins (p : Duality t F T U) (eq : U = F.map tag) (r : i < 8)
    (s : 2 ≤ pop t F i) :
    (cut (project i) F tag).length = 12 ∧ Closed (project i) t F tag ∧
    branchesAt (project i) t F tag = 8 ∧ losses (project i) t F tag = 0 ∧
    excess (project i) t F tag = 0 ∧ (project i).Exact T (patterns i) := by
  obtain ⟨m,a,b,q⟩ := force p s
  obtain ⟨v,_,e⟩ := account p eq r
  have w : (cut (project i) F tag).length = 12 := by
    rw [p.bill,eq,List.filter_map,List.length_map] at m;exact m
  unfold tallyAt priceAt at e
  dsimp only at e
  exact ⟨w,closed _ p eq (by omega),by omega,by omega,by omega,q⟩
#print axioms MC.Ports.twins
#print axioms MC.Ports.outside
end MC.Ports
