import ReplayCheck
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

/-- Missing targets give a lower bound even with arbitrary cancellation,
unused intermediate values, and unlimited depth in the patch. -/
theorem missingBound (s : i ∈ positions) (a : Makes I i t)
    (m : ∀ x ∈ primary (col i), x ∉ I) : 4 ≤ t := by
  obtain ⟨K,_,n,u⟩ := a
  obtain ⟨d,l,_⟩ := Ripple.outputFacts s
  have v : primary (col i) ⊆ K.map val :=
    fun _ h => (List.mem_append.mp (u h)).resolve_right (m _ h)
  have h := subLen d v
  rw [l,List.length_map] at h
  exact Nat.le_trans h n

theorem termBound {L : List Nat} (s : i ∈ L) (B : Nat → Nat) :
    B i ≤ (L.map B).sum := by
  induction L with
  | nil => simp at s
  | cons j L ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp s with rfl|m
    · omega
    have := ih m;omega

def forkMap (x : Mask) : Mask :=
  if ([0x40800040,0x408080c0,0x40800848,0x40c08080,0xc0408080,0x8080c040,0x80c04080] :
    Word).contains x then x ^^^ 0x40000040 else x

def triangleMap (x : Mask) : Mask :=
  if ([0x40800040,0x20802000,0x408080c0,0x40c08080,0xc0408080,0x8080c040,0x80c04080] :
    Word).contains x then x ^^^ 0x800000 else x

def budget (i : Nat) := if i = 7 then 4 else 0

def testFour (F : List Gate) (ρ : Mask → Mask) (n : Nat) :=
  Lens.test F && checks F ρ && ((F.filter (savedB F ρ)).length == n) &&
    ((primary (col 7)).all fun x => !(stockB F ρ 7).contains x) &&
    positions.all (fun i => damages ρ i == budget i &&
      (wrong ρ i).all (fun x => (stage F).contains (diff ρ x)))

def Four (F : List Gate) (n : Nat) :=
  (∃ ρ, Edit F ρ) ∧ ∀ ρ, Edit F ρ →
    savings F ρ = n ∧
    (∀ i ∈ positions, Patch F ρ i (budget i)) ∧
    (∀ B : Nat → Nat, (∀ i ∈ positions, Patch F ρ i (B i)) →
      4 ≤ (positions.map B).sum)

theorem fourOfTest (v : testFour F τ t) : Four F t := by
  simp only [testFour,Bool.and_eq_true,List.all_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,
    List.contains_iff_mem,beq_iff_eq] at v
  obtain ⟨⟨⟨⟨a,b⟩,k⟩,m⟩,d⟩ := v
  obtain ⟨p,w⟩ := Lens.sound a
  have e := readEdit w b
  rw [savedEq w] at k
  refine ⟨⟨_,e⟩,?_⟩
  intro ρ h
  refine ⟨(sameSavings p h e).trans k,?_,?_⟩
  · intro i s
    rw [Patch,sameStock p h e,← (d i s).1,← Nat.zero_add (damages τ i)]
    apply byKeys (G:=[]) (fun _ u => haveOutput p τ s u) True.intro
    exact fun x u => List.mem_append_right _ (List.mem_append_right _
      (List.mem_cons_of_mem _ ((d i s).2 _ u)))
  intro B j
  have s : 7 ∈ positions := by decide
  have y := j 7 s
  rw [Patch,sameStock p h e,← stockEq w s] at y
  exact Nat.le_trans (missingBound s y m) (termBound s _)

theorem forkFour : Four Lens.fork 1 :=
  fourOfTest (τ:=forkMap) (by native_decide)

theorem triangleFour : Four Lens.triangle 2 :=
  fourOfTest (τ:=triangleMap) (by native_decide)

theorem totalBudget : (positions.map budget).sum = 4 := by decide

def Cheap (F : List Gate) :=
  ∃ ρ, Edit F ρ ∧ ∃ B : Nat → Nat,
    (∀ i ∈ positions, Patch F ρ i (B i)) ∧ (positions.map B).sum ≤ savings F ρ

theorem Four.refutes (a : Four F t) (n : t < 4) : ¬Cheap F := by
  rintro ⟨ρ,e,B,q,w⟩
  obtain ⟨k,_,l⟩ := a.2 ρ e
  have := l B q
  omega

theorem forkSeparation :
    Valid Lens.fork ∧ Lens.fork.length = 89 ∧ routedCost Lens.fork = 91 ∧
    ¬Cheap Lens.fork ∧ Bundle.Valid (Lens.rerun Lens.fork 6 branch) ∧
    Bundle.totalCost (Lens.rerun Lens.fork 6 branch) = 88 := by
  obtain ⟨p,n,z,_,_,_,_,u,v⟩ := Lens.forkResult
  exact ⟨p,n,z,forkFour.refutes (by decide),u,v⟩

theorem triangleSeparation :
    Valid Lens.triangle ∧ Lens.triangle.length = 89 ∧ routedCost Lens.triangle = 90 ∧
    ¬Cheap Lens.triangle := by
  obtain ⟨p,n,c,_⟩ := Lens.triangleResult
  exact ⟨p,n,c,triangleFour.refutes (by decide)⟩

end
end MC.Cut.Strip.Replay
