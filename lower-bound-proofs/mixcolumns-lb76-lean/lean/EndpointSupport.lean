import Global
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}

def doubles (t : Bool) (T : List Gate) := (core t).filter fun y => degreeAt T y == 2

def supported (t : Bool) (T : List Gate) := (doubles t T).filter fun y =>
  (doubles t T).any fun z => y != z && (pairedHeavy t T).contains (y ^^^ z)

theorem doubleMem (p : Duality t F T U) {x y : Mask} (i : y ∈ allocated t F U x) :
    y ∈ doubles (!t) T := by
  obtain ⟨c,b,_⟩ := allocatedInfo i
  have j := atBoundary p.dual p.back c (p.balance y)
  exact List.mem_filter.mpr ⟨c,beq_iff_eq.mpr (by omega)⟩

theorem allocatedDouble (p : Duality t F T U) (cost : Least F.length)
    (i : x ∈ completed t F U) :
    (allocated t F U x).length = 2 ∧ (allocated t F U x).Nodup ∧
    allocated t F U x ⊆ supported (!t) T := by
  have m := (List.mem_filter.mp i).2
  simp only [completeTriple,Bool.and_eq_true,beq_iff_eq] at m
  obtain ⟨_,sub,y,my,z,mz,n,rfl⟩ := realize p cost i
  have zz := doubleMem p mz
  have yy := doubleMem p my
  have v : y ∈ supported (!t) T := List.mem_filter.mpr ⟨yy,
    List.any_eq_true.mpr ⟨z,zz,by simp [n,sub]⟩⟩
  have w : z ∈ supported (!t) T := List.mem_filter.mpr ⟨zz,
    List.any_eq_true.mpr ⟨y,yy,by simp [Ne.symm n,BitVec.xor_comm z y,sub]⟩⟩
  have l := m.2
  refine ⟨l,?_⟩
  generalize allocated t F U x = L at my mz l ⊢
  match L with
  | [a,b] =>
    simp only [List.mem_cons,List.not_mem_nil,or_false] at my mz
    rcases my with rfl|rfl <;> rcases mz with rfl|rfl <;> simp_all only [ne_eq,not_true_eq_false,
      List.nodup_cons,List.not_mem_nil,List.nodup_nil,List.mem_cons,or_false,and_true,
      List.cons_subset,List.nil_subset]
    all_goals grind
  | [] | [_] | _::_::_::_ => simp at l

theorem supportSize (p : Duality t F T U) (cost : Least F.length) :
    2*(completed t F U).length ≤ (supported (!t) T).length := by
  have aux (L : Word) (nd : L.Nodup) (s : L ⊆ completed t F U) :
      (L.flatMap (allocated t F U)).length = 2*L.length ∧
        (L.flatMap (allocated t F U)).Nodup ∧
        L.flatMap (allocated t F U) ⊆ supported (!t) T := by
    induction L with
    | nil => simp
    | cons x L ih =>
      obtain ⟨i,j⟩ := List.cons_subset.mp s
      obtain ⟨u,v⟩ := List.nodup_cons.mp nd
      obtain ⟨a,b,c⟩ := ih v j
      obtain ⟨l,w,k⟩ := allocatedDouble p cost i
      rw [List.flatMap_cons,List.length_append,List.length_cons]
      refine ⟨by omega,List.nodup_append.mpr ⟨w,b,?_⟩,List.append_subset.mpr ⟨k,c⟩⟩
      intro y my z mz eq
      subst z
      obtain ⟨b,mb,tb⟩ := List.mem_flatMap.mp mz
      have oa := allocatedInfo my
      have ob := allocatedInfo tb
      exact u ((assignedUniq p.recd oa.2.1 oa.2.2 ob.2.2).symm ▸ mb)
  obtain ⟨l,n,m⟩ := aux (completed t F U) (((wiresND p.fr).filter _).filter _) (List.Subset.refl _)
  rw [←l];exact subLen n m

def isolated (t : Bool) (T : List Gate) :=
  (doubles t T).filter fun y => !(supported t T).contains y

theorem supportedPressure (p : Duality t F T U) (q : Duality (!t) T F V)
    (cost : Least F.length) (same : F.length = T.length)
    (z : (mass t F oddMask : Int) = 2*X F) :
    3*((doubles (!t) T).length : Int) + (isolated (!t) T).length + 12*X F ≤
      6*(F.length : Int) := by
  have dis : ((supported (!t) T) ++ isolated (!t) T).Nodup := by
    have n : (doubles (!t) T).Nodup := (endpoints (!t)).2.2.2.2.2.2.1.filter _
    refine List.nodup_append.mpr ⟨n.filter _,n.filter _,?_⟩
    intro y i z j m
    subst z
    have := (List.mem_filter.mp j).2
    simp [i] at this
  have cap := subLen (ys:=doubles (!t) T) dis
    (List.append_subset.mpr ⟨fun _ m => (List.mem_filter.mp m).1,fun _ m => (List.mem_filter.mp m).1⟩)
  rw [List.length_append] at cap
  have d : (doubles (!t) T).length ≤ (U.filter (singleCore (!t) U)).length := by
    apply subLen ((endpoints (!t)).2.2.2.2.2.2.1.filter _)
    intro x i
    obtain ⟨m,c⟩ := List.mem_filter.mp i
    have l := atBoundary p.dual p.back m (p.balance x)
    have u : U.count x = 1 := by simp at c;omega
    exact List.mem_filter.mpr ⟨List.count_pos_iff.mp (by omega),by simp [singleCore,m,u]⟩
  have b := manyCompleted p cost
  have c := supportSize p cost
  have e := massBalance q same z
  omega

theorem doublesLower (p : Duality t F T U) :
    Rim.load (!t) T ≤ 64 + ((doubles (!t) T).length : Int) +
      2*(overflowAt (!t) T : Int) := by
  have k := rimCount p (W:=core (!t)) (fun _ i => i)
  have l : (core (!t)).length = 64 := by cases t <;> rfl
  have n : ((core (!t)).filter fun x => U.count x == 1).length ≤
      (doubles (!t) T).length := by
    apply subLen ((endpoints (!t)).2.2.2.2.2.2.1.filter _)
    intro x i
    obtain ⟨m,c⟩ := List.mem_filter.mp i
    have b := atBoundary p.dual p.back m (p.balance x)
    exact List.mem_filter.mpr ⟨m,beq_iff_eq.mpr (by simp at c;omega)⟩
  unfold Rim.load overflowAt
  omega

theorem isolated76 (s : Stable F T e a) (n : F.length = 76) :
    12*X F + (isolated true T).length ≤ 366 ∧
    12*X T + (isolated false F).length ≤ 363 ∧
    (Rim.load false F = 96 →
      12*X F + (isolated true T).length ≤ 360 ∧
      12*X T + (isolated false F).length ≤ 360) := by
  obtain ⟨U,V,p,q,u,v⟩ := Pieces.both s
  have f := supportedPressure p q s.minimum s.sameLength.symm v
  have g := supportedPressure q p (s.sameLength.symm ▸ s.minimum) s.sameLength u
  have j := doublesLower p
  have k := doublesLower q
  have r := (Peak.symmetric s n).2.2.2.2.1
  obtain ⟨i,o,_⟩ := Island.ordinaryCount s n
  simp only [Island.threePairs,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at i
  simp only [Bool.not_false,Bool.not_true,s.sameLength] at f g j k
  omega

def Covered (t : Bool) (T : List Gate) : Prop :=
  ∀ y ∈ core t, degreeAt T y = 2 → ∃ z ∈ core t, degreeAt T z = 2 ∧ y ≠ z ∧
    y ^^^ z ∈ wires T ∧ 3 ≤ degreeAt T (y ^^^ z)

theorem covered (b : (isolated t T).length = 0) : Covered t T := by
  intro y i d
  have m : y ∈ doubles t T := List.mem_filter.mpr ⟨i,beq_iff_eq.mpr d⟩
  have u : y ∈ supported t T := by
    apply Classical.byContradiction
    intro no
    have h : y ∈ isolated t T := List.mem_filter.mpr ⟨m,by simp [no]⟩
    have := List.length_pos_of_mem h
    omega
  obtain ⟨z,mz,k⟩ := List.any_eq_true.mp (List.mem_filter.mp u).2
  obtain ⟨iz,e⟩ := List.mem_filter.mp mz
  simp only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem] at k
  obtain ⟨x,c⟩ := List.mem_filter.mp k.2
  exact ⟨z,iz,beq_iff_eq.mp e,k.1,x,of_decide_eq_true (Bool.and_eq_true_iff.mp c).1⟩

theorem covered76 (s : Stable F T e a) (n : F.length = 76) (b : Rim.load false F = 96) :
    (X F = 30 → Covered true T) ∧ (X T = 30 → Covered false F) := by
  obtain ⟨i,j⟩ := (isolated76 s n).2.2 b
  exact ⟨fun _ => covered (by omega),fun _ => covered (by omega)⟩

#print axioms covered76
end MC.Reverse.Label
