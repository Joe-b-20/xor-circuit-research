import TagTotal
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}
theorem massBalance (q : Duality (!t) T F V) (same : F.length = T.length)
    (z : (mass t F oddMask : Int) = 2*X F) :
    (mass t F ev : Int) + 2*X F = F.length := by
  have m (D : Test) : mass t F D = (V.filter D).length := by simpa using q.bill D
  have l : V.length = T.length := by
    have aux {F : List Gate} {d : Vector} {L : Word} (h : Record F d L) : L.length = F.length := by
      induction h <;> simp_all
    exact aux q.recd
  rw [← z,m,m,same,←l]
  clear q l z same m
  induction V with
  | nil => simp
  | cons x W ih =>
    rw [List.filter_cons,List.filter_cons]
    have e : ev x = !oddMask x := rfl
    cases h : oddMask x <;> simp [e,h] <;> omega

def thin (t : Bool) (T : List Gate) := (helpers t T).filter fun x => degreeAt T x == 3

theorem thinCount (p : Duality t F T U) :
    ((core (!t)).filter fun x => U.count x == 1).length + (thin (!t) T).length ≤
      (U.filter (singleOdd U)).length := by
  rw [←List.length_append]
  apply subLen
  · apply List.nodup_append.mpr
    refine ⟨(endpoints (!t)).2.2.2.2.2.2.1.filter _,((ndOdd p.back).filter _).filter _,?_⟩
    intro x i y j hxy;subst y
    exact (helperOk (List.mem_filter.mp j).1).1 (List.mem_filter.mp i).1
  intro x m
  suffices h : oddMask x = true ∧ U.count x = 1 by
    exact List.mem_filter.mpr ⟨List.count_pos_iff.mp (by omega),by simp [singleOdd,h]⟩
  rcases List.mem_append.mp m with i|j
  · obtain ⟨u,v⟩ := List.mem_filter.mp i
    exact ⟨boundary_odd _ _ u,by simpa using v⟩
  obtain ⟨u,v⟩ := List.mem_filter.mp j
  obtain ⟨out,odd⟩ := helperOk u
  simp at v
  exact ⟨odd,by rw [p.count,weight,if_neg out,v]⟩

theorem rimCount (p : Duality t F T U) (s : W ⊆ core (!t)) :
    visits (T.flatMap eqn) W ≤ (W.length : Int) +
      ((W.filter fun x => U.count x == 1).length : Int) +
      2 * ((W.map (spill T)).sum : Int) := by
  induction W with
  | nil => simp [visits]
  | cons x W ih =>
    obtain ⟨i,u⟩ := List.cons_subset.mp s
    specialize ih u
    have k := Matching.atBoundary p.dual p.back i (p.balance x)
    unfold visits at *
    rw [List.map_cons,List.sum_cons,List.length_cons,List.filter_cons,List.map_cons,List.sum_cons]
    change (degreeAt T x : Int) + _ ≤ _
    unfold spill at *
    split
    · simp only [List.length_cons]; omega
    next b => simp at b; omega

theorem pressure (p : Duality t F T U) (q : Duality (!t) T F V)
    (cost : Least F.length) (same : F.length = T.length)
    (z : (mass t F oddMask : Int) = 2*X F) :
    Rim.load (!t) T + 4*X F + (thin (!t) T).length ≤
    64 + 2*(F.length : Int) + 2*(overflowAt (!t) T : Int) := by
  have r := rimCount p (W:=core (!t)) (fun _ m => m)
  have l : (core (!t)).length = 64 := by cases t <;> rfl
  rw [l] at r
  have d := thinCount p
  have b := evenCap p cost
  have e := massBalance q same z
  unfold Rim.load overflowAt
  omega

#print axioms pressure
end MC.Reverse.Label
