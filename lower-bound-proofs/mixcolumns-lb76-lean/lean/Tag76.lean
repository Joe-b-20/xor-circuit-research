import TagTax
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}

def surcharge (F T : List Gate) (t : Bool) := max (totalTax F) (thin (!t) T).length

theorem bothBounds (s : Stable F T e a) :
    Rim.load true T + 4*X F + surcharge F T false ≤
      64 + 2*(F.length : Int) + 2*(overflowAt true T : Int) ∧
    Rim.load false F + 4*X T + surcharge T F true ≤
      64 + 2*(F.length : Int) + 2*(overflowAt false F : Int) := by
  obtain ⟨U,V,p,q,u,v⟩ := Pieces.both s
  have r := pressure p q s.minimum s.sameLength.symm v
  have w := taxPressure p q s.minimum s.sameLength.symm v
  have k := pressure q p (s.sameLength.symm ▸ s.minimum) s.sameLength u
  have l := taxPressure q p (s.sameLength.symm ▸ s.minimum) s.sameLength u
  have := s.sameLength
  simp only [surcharge,Bool.not_false,Bool.not_true] at *
  omega

theorem limits76 (s : Stable F T e a) (n : F.length = 76) :
    X F ≤ 30 ∧ X T ≤ 30 ∧
    (X F = 30 → surcharge F T false ≤ 2) ∧
    (X T = 30 → surcharge T F true ≤ 1) ∧
    (Rim.load false F = 97 → overflowAt false F = 0 → X T ≤ 29) ∧
    (Rim.load false F = 96 → X F = 30 → surcharge F T false = 0) ∧
    (Rim.load false F = 96 → X T = 30 → surcharge T F true = 0) := by
  obtain ⟨r,w⟩ := bothBounds s
  obtain ⟨g,b,_,_⟩ := Island.ordinaryCount s n
  simp only [Island.threePairs,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at g
  have h := (Peak.symmetric s n).2.2.2.2.1
  omega

theorem atMostThree (c : totalTax F = 0) (i : x ∈ wires F) (o : oddMask x = false) :
    degreeAt F x ≤ 3 := by
  have m : tax (degreeAt F x) ∈ (((wires F).filter ev).map fun x => tax (degreeAt F x)) :=
    List.mem_map_of_mem (f:=fun x => tax (degreeAt F x)) (List.mem_filter.mpr ⟨i,by simp [ev,o]⟩)
  have one {a : Nat} {L : List Nat} (i : a ∈ L) : a ≤ L.sum := by
    induction L with
    | nil => contradiction
    | cons y L ih => rw [List.sum_cons];rcases List.mem_cons.mp i with rfl|j;omega;specialize ih j;omega
  have k := one m
  unfold totalTax at c
  rw [c] at k
  unfold tax at k;split at k <;> omega

theorem balanced76 (s : Stable F T e a) (n : F.length = 76)
    (b : Rim.load false F = 96) (hi : X F = 30) :
    (∀ x ∈ wires F, oddMask x = false → degreeAt F x ≤ 3) ∧
    (∀ x ∈ helpers true T, 4 ≤ degreeAt T x) := by
  have k := (limits76 s n).2.2.2.2.2.1 b hi
  change max (totalTax F) (thin true T).length = 0 at k
  refine ⟨fun _ i o => atMostThree (by omega) i o,?_⟩
  intro x m
  obtain ⟨U,V,p,q⟩ := Dual.paired s
  have a := List.count_pos_iff.mpr (p.used m)
  have d : U.count x = degreeAt T x - 2 := by
    rw [p.count,weight,Bool.not_false,if_neg (helperOk m).1]
  have ne : degreeAt T x ≠ 3 := by
    intro b
    have u : x ∈ thin true T := List.mem_filter.mpr ⟨m,by simp [b]⟩
    have := List.length_pos_of_mem u
    omega
  omega

#print axioms limits76
#print axioms balanced76
end MC.Reverse.Label
