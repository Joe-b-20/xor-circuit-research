import LensNinety
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000

def sweep : List Gate → Word → Word
  | [], L => L
  | g::gs, L => sweep gs (if L.contains (val g) then g.1 :: g.2 :: L else L)

def found (F : List Gate) (i : Nat) := sweep F (primary (col i))

def tableOK (F : List Gate) := positions.all fun i =>
  let L := found F i
  (primary (col i)).all L.contains &&
    F.all fun g => !L.contains (val g) || (L.contains g.1 && L.contains g.2)

def marked (F : List Gate) (i : Nat) (x : Mask) :=
  (found F i).contains x || ((i == 0 || i == 3) &&
    (found F (i+1)).contains x && (box (stage F) (i+1) F).contains x)

def dues (F : List Gate) (i : Nat) (g : Gate) :=
  marked F i (val g) && !(box (stage F) i F).contains (val g)
def unitsAt (F : List Gate) (g : Gate) :=
  (if (stage F).contains (val g) then 1 else 0) + (positions.filter fun i => dues F i g).length
def discounted (F : List Gate) (P : Nat → Gate → Bool) :=
  kept F + (positions.map fun i => (F.filter fun g => dues F i g && P i g).length).sum

def pivotOK (F : List Gate) (t : Nat) (h : Gate) :=
  (val h).getLsbD t && positions.all fun i => F.all fun g =>
    !(dues F i g && !(window i).getLsbD t &&
      (((stage F).contains g.1 && g.1.getLsbD t) ||
      ((stage F).contains g.2 && g.2.getLsbD t))) || g == h
def numbers (F : List Gate) :=
  ((F.map (unitsAt F)).sum,(F.map fun g => unitsAt F g - 1).sum,
    (F.map fun g => 1 - unitsAt F g).sum,discounted F (live F))

variable {F G : List Gate} {x : Mask} {i t : Nat} {h : Gate}
open Classical
theorem known (s : G ⊆ F) (L : Word) (a : ∀ y ∈ L, path F i y) :
    ∀ y ∈ sweep G L, path F i y := by
  induction G generalizing L with
  | nil => exact a
  | cons g G ih =>
    obtain ⟨m,u⟩ := List.cons_subset.mp s
    rw [sweep];apply ih u
    split
    next b =>
      intro y n
      have v := a _ (List.contains_iff_mem.mp b)
      rcases List.mem_cons.mp n with rfl|r
      · exact pathParent m (.inl rfl) v
      rcases List.mem_cons.mp r with rfl|r
      · exact pathParent m (.inr rfl) v
      exact a _ r
    exact a

theorem iffFound (w : tableOK F) (s : i ∈ positions) : x ∈ found F i ↔ path F i x := by
  constructor
  · exact known (List.Subset.refl F) _ (fun y m => ⟨y,m,.here⟩) x
  rintro ⟨y,k,e⟩
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp w _ s)
  replace k := List.contains_iff_mem.mp (List.all_eq_true.mp a _ k)
  induction e with
  | here => exact k
  | @via z g v m u ih =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ((Bool.or_eq_true_iff.mp
      (List.all_eq_true.mp b _ m)).resolve_left (by
        rw [List.contains_iff_mem.mpr k];decide))
    apply ih
    rcases u with rfl|rfl
    · exact List.contains_iff_mem.mp l
    exact List.contains_iff_mem.mp r

theorem equalMark (w : tableOK F) (s : i ∈ positions) : marked F i x = usedAt F i x := by
  apply Bool.eq_iff_iff.mpr
  simp only [marked,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,
    usedAt,decide_eq_true_eq,iffFound w s]
  by_cases e : i = 0 ∨ i = 3
  · have d : i+1 ∈ positions := by rcases e with rfl|rfl <;> decide
    simp only [iffFound w d,and_assoc]
  simp [e]

theorem equalDues (w : tableOK F) (s : i ∈ positions) : dues F i = privateAt F i := by
  funext g;rw [dues,privateAt,equalMark w s]

theorem equalUnits (w : tableOK F) : unitsAt F = weightAt F := by
  funext g
  have e : positions.filter (fun i => dues F i g) = usesAt F g :=
    List.filter_congr (fun _ h => by rw [equalDues w h])
  rw [unitsAt,e,weightAt,retained];by_cases a : val g ∈ stage F <;> simp [a]

theorem equalDiscount (w : tableOK F) (P : Nat → Gate → Bool) :
    discounted F P = kept F + (positions.map fun i =>
      (F.filter fun g => privateAt F i g && P i g).length).sum := by
  rw [discounted]
  congr 2
  exact List.map_congr_left (fun _ h => by rw [equalDues w h])

theorem checked (w : tableOK F) :
    numbers F = (routedCost F,repeats F,absent F,cost F) := by
  rw [numbers,equalUnits w,Routes.recount,equalDiscount w];rfl

theorem checkPivot (w : tableOK F) (v : pivotOK F t h) : Pivot F t h := by
  obtain ⟨d,e⟩ := Bool.and_eq_true_iff.mp v
  refine ⟨d,?_⟩
  rintro j g ⟨m,k,a,l⟩
  obtain ⟨s,u⟩ := List.mem_filter.mp k
  have b := List.all_eq_true.mp (List.all_eq_true.mp e j s) g m
  apply beq_iff_eq.mp;apply (Bool.or_eq_true_iff.mp b).resolve_left
  rw [equalDues w s,u,a]
  simp only [Bool.not_false,Bool.true_and,Bool.not_eq_true',Bool.eq_false_iff]
  exact fun n => n (by simpa using l)

theorem changed (w : tableOK F) :
    discounted F (neededAt t h) = Bundle.totalCost (rerun F t h) := by
  rw [equalDiscount w,Bundle.totalCost]
  have z : Bundle.size (rerun F t h) = fun i =>
      (F.filter fun g => privateAt F i g && neededAt t h i g).length := by
    funext i;simp [Bundle.size,rerun,replay]
  rw [z];rfl
end MC.Cut.Strip.Lens
