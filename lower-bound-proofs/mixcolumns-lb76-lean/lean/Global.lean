import TagSlots
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}

def pivot (g : Gate) : Mask :=
  if oddMask g.1 then if oddMask g.2 then val g else g.2 else g.1

theorem pivotSpec (g : Gate) : pivot g ∈ eqn g ∧ ev (pivot g) := by
  cases i : oddMask g.1 <;> cases j : oddMask g.2 <;>
   simp [pivot,eqn,i,j,ev,val,odd_additive _ _]

def assigned (x : Mask) : List Gate → Word → Word
  | g::G, r::L => if x = pivot g then r::assigned x G L else assigned x G L
  | _,_ => []

theorem assignedSub (x : Mask) (h : Record F d U) : (assigned x F U).Sublist (tags x F U) := by
  induction h with
  | nil => simp [assigned,tags]
  | @step G u L g r recd ih =>
    rw [assigned,tags]
    by_cases b : x = pivot g
    · subst x;rw [if_pos rfl,if_pos (pivotSpec g).1];exact ih.cons₂ r
    rw [if_neg b];split
    · exact ih.cons r
    exact ih

theorem assignedMem (x : Mask) (h : Record F d U) : assigned x F U ⊆ U := by
  induction h with
  | nil => exact List.Subset.refl _
  | @step G u L g r recd ih =>
    rw [assigned];split
    · exact List.cons_subset_cons _ ih
    exact fun _ m => List.mem_cons_of_mem _ (ih m)

theorem assignedUniq {y z : Mask} (h : Record F d U) (one : U.count z = 1)
    (m : z ∈ assigned x F U) (n : z ∈ assigned y F U) : x = y := by
  induction h with
  | nil => contradiction
  | @step G u L g r recd ih =>
    rw [assigned] at m n
    rw [List.count_cons] at one
    by_cases p : z = r
    · subst r
      simp at one
      have mx : z ∉ assigned x G L := fun i => Nat.ne_of_gt (List.count_pos_iff.mpr (assignedMem _ recd i)) one
      have my : z ∉ assigned y G L := fun i => Nat.ne_of_gt (List.count_pos_iff.mpr (assignedMem _ recd i)) one
      split at m <;> split at n <;> grind
    simp [Ne.symm p] at one m n
    apply ih one
    · split at m <;> simpa [p] using m
    split at n <;> simpa [p] using n

theorem assignedCover (D : Test) (h : Record F d U) (ok : Run t F) :
    (U.filter D).length ≤ (((wires F).filter ev).map fun x =>
      ((assigned x F U).filter D).length).sum := by
  suffices aux : ∀ W : Word, (∀ g ∈ F, pivot g ∈ W) →
      (U.filter D).length ≤ (W.map fun x => ((assigned x F U).filter D).length).sum by
    exact aux _ fun g m => List.mem_filter.mpr ⟨allWires ok.1 m (pivotSpec g).1,(pivotSpec g).2⟩
  intro W
  clear ok
  induction h with
  | nil => simp
  | @step G u L g r recd ih =>
    intro s
    specialize ih (fun _ m => s _ (List.mem_cons_of_mem _ m))
    have k := s g List.mem_cons_self
    have inc (A : Word) :
        (A.map fun x => ((assigned x (g::G) (r::L)).filter D).length).sum =
        (A.map fun x => ((assigned x G L).filter D).length).sum +
        (A.filter fun x => decide (x = pivot g) && D r).length := by
      induction A with
      | nil => simp
      | cons y A aux =>
        rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,aux,assigned]
        by_cases b : y = pivot g <;> cases dr : D r <;>
          simp [b,dr] <;> omega
    rw [inc W,List.filter_cons]
    split
    next dr =>
      have a : pivot g ∈ W.filter (fun y => decide (y = pivot g) && D r) := by simp [k,dr]
      have := List.length_pos_of_mem a
      rw [List.length_cons];omega
    omega

def allocated (t : Bool) (F : List Gate) (U : Word) (x : Mask) :=
  (assigned x F U).filter (singleCore (!t) U)

def completeTriple (t : Bool) (F : List Gate) (U : Word) (x : Mask) :=
  degreeAt F x == 3 && (allocated t F U x).length == 2

def completed (t : Bool) (F : List Gate) (U : Word) :=
  ((wires F).filter ev).filter (completeTriple t F U)

theorem localRate (p : Duality t F T U) (cost : Least F.length)
    (i : x ∈ (wires F).filter ev) :
    2*(allocated t F U x).length ≤ 3*weight t F x +
      (if completeTriple t F U x then 1 else 0) := by
  have o : oddMask x = false := by simpa [ev] using (List.mem_filter.mp i).2
  have out : x ∉ core t := fun j => by rw [boundary_odd t _ j] at o;contradiction
  obtain ⟨l,z,u⟩ := atWire p.recd (proper p.ok cost) x
  rw [away out] at z
  have k := paid (!t) z u
  have s : (allocated t F U x).length ≤ ((tags x F U).filter (singleCore (!t) U)).length :=
    ((assignedSub x p.recd).filter _).length_le
  rw [l] at k
  rw [weight,if_neg out]
  unfold tax at k
  simp only [completeTriple,Bool.and_eq_true,beq_iff_eq]
  split <;> split at k <;> omega

theorem manyCompleted (p : Duality t F T U) (cost : Least F.length) :
    2*(U.filter (singleCore (!t) U)).length ≤
      3*mass t F ev + (completed t F U).length := by
  have k := assignedCover (singleCore (!t) U) p.recd p.ok
  refine Nat.le_trans (Nat.mul_le_mul_left _ k) ?_
  unfold completed mass
  suffices ∀ L : Word, L ⊆ (wires F).filter ev →
      2*(L.map fun x => (allocated t F U x).length).sum ≤
      3*(L.map (weight t F)).sum + (L.filter (completeTriple t F U)).length
    from this _ (List.Subset.refl _)
  intro L
  induction L with
  | nil => simp
  | cons x L ih =>
    intro sub
    obtain ⟨i,j⟩ := List.cons_subset.mp sub
    specialize ih j
    have a := localRate p cost i
    simp only [List.map_cons,List.sum_cons,List.filter_cons]
    split <;> simp_all only [List.length_cons,if_true,Bool.false_eq_true,if_false] <;> omega

/-- The associated even wire has a pair of distinct degree-two endpoints.
The assignment makes the endpoints disjoint across different triples. -/
def realization (t : Bool) (F : List Gate) (U : Word) (x r : Mask) :=
  ∃ y ∈ allocated t F U x, ∃ z ∈ allocated t F U x, y ≠ z ∧ r = y ^^^ z

def pairedHeavy (t : Bool) (T : List Gate) :=
  (wires T).filter fun x => decide (3 ≤ degreeAt T x) &&
    (pairs ((core t).filter fun y => degreeAt T y == 2)).contains x

theorem realize (p : Duality t F T U) (cost : Least F.length)
    (i : x ∈ completed t F U) :
    ∃ r ∈ pairedHeavy (!t) T, realization t F U x r := by
  obtain ⟨m,b⟩ := List.mem_filter.mp i
  have o : oddMask x = false := by simpa [ev] using (List.mem_filter.mp m).2
  have out : x ∉ core t := fun j => by rw [boundary_odd t _ j] at o;contradiction
  obtain ⟨l,z,u⟩ := atWire p.recd (proper p.ok cost) x
  rw [away out] at z
  simp only [completeTriple,Bool.and_eq_true,beq_iff_eq] at b
  rw [b.1] at l
  have use : (allocated t F U x).Sublist (tags x F U) :=
    (List.filter_sublist).trans (assignedSub x p.recd)
  obtain ⟨y,w,pair⟩ : ∃ y w, allocated t F U x = [y,w] := by
    have len := b.2
    match h : allocated t F U x with
    | [y,w] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp [h] at len
  have my : y ∈ allocated t F U x := by simp [pair]
  have mw : w ∈ allocated t F U x := by simp [pair]
  have j := (List.mem_filter.mp my).2
  have k := (List.mem_filter.mp mw).2
  simp only [singleCore,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at j k
  rw [pair] at use
  have ne : y ≠ w := by
    intro eq;subst w
    have := Nat.le_trans (use.count_le y) (u y)
    simp [j.2] at this
  have third : y ^^^ w ∈ tags x F U := by
    generalize tags x F U = L at l z use ⊢
    match L with
    | [a,b,c] =>
      have i := use.subset
      simp [xx] at z
      simp at i ⊢
      rcases i with ⟨i,j⟩
      rcases i with rfl|rfl|rfl <;> rcases j with rfl|rfl|rfl <;> bv_decide
    | [] | [_] | [_,_] | _::_::_::_::L => simp at l
  have positive : 0 < U.count (y ^^^ w) :=
    Nat.lt_of_lt_of_le (List.count_pos_iff.mpr third) (u _)
  have wt := p.inside (List.count_pos_iff.mp positive)
  have nb : y ^^^ w ∉ core (!t) := by
    intro h
    have := boundary_odd _ _ h
    simp [odd_additive _ _,boundary_odd _ _ j.1,boundary_odd _ _ k.1] at this
  rw [p.count,weight,if_neg nb] at positive
  have b₁ := atBoundary p.dual p.back j.1 (p.balance y)
  have b₂ := atBoundary p.dual p.back k.1 (p.balance w)
  refine ⟨_,List.mem_filter.mpr ⟨wt,Bool.and_eq_true_iff.mpr ⟨decide_eq_true (by omega),?_⟩⟩,
    y,my,w,mw,ne,rfl⟩
  exact List.contains_iff_mem.mpr (in_pairs (List.mem_filter.mpr ⟨j.1,beq_iff_eq.mpr (by omega)⟩)
    (List.mem_filter.mpr ⟨k.1,beq_iff_eq.mpr (by omega)⟩))

theorem allocatedInfo {y : Mask} (i : y ∈ allocated t F U x) :
    y ∈ core (!t) ∧ U.count y = 1 ∧ y ∈ assigned x F U := by
  obtain ⟨k,m⟩ := List.mem_filter.mp i
  simp only [singleCore,Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at m
  exact ⟨m.1,m.2,k⟩

theorem distinctRealization {x' r : Mask} (p : Duality t F T U)
    (i : realization t F U x r) (j : realization t F U x' r) : x = x' := by
  obtain ⟨y,my,z,mz,ne,rfl⟩ := i
  obtain ⟨a,ma,b,mb,ne',eq⟩ := j
  obtain ⟨cy,uy,hy⟩ := allocatedInfo my
  obtain ⟨cz,uz,hz⟩ := allocatedInfo mz
  obtain ⟨ca,_,ha⟩ := allocatedInfo ma
  obtain ⟨cb,_,hb⟩ := allocatedInfo mb
  apply Classical.byContradiction;intro h
  have yy : y ≠ a := fun k => h (assignedUniq p.recd uy hy (k.symm ▸ ha))
  have yz : y ≠ b := fun k => h (assignedUniq p.recd uy hy (k.symm ▸ hb))
  have zy : z ≠ a := fun k => h (assignedUniq p.recd uz hz (k.symm ▸ ha))
  have zz : z ≠ b := fun k => h (assignedUniq p.recd uz hz (k.symm ▸ hb))
  have nd : [y,z,a,b].Nodup := by simp [ne,ne',yy,yz,zy,zz]
  have sub : [y,z,a,b] ⊆ core (!t) := by simp [cy,cz,ca,cb]
  have w := zeroSix nd sub (by simp [xx];bv_decide) (by simp)
  simp at w

theorem heavySize (p : Duality t F T U) (cost : Least F.length) :
    (completed t F U).length ≤ (pairedHeavy (!t) T).length := by
  exact numberBy (((wiresND p.fr).filter _).filter _) (realization t F U)
    (fun _ i => realize p cost i) (fun _ _ _ _ _ => distinctRealization p)

theorem pairedPressure (p : Duality t F T U) (q : Duality (!t) T F V)
    (cost : Least F.length) (same : F.length = T.length)
    (z : (mass t F oddMask : Int) = 2*X F) :
    2*Rim.load (!t) T + 6*X F ≤ 128 + 3*(F.length : Int) +
      4*(overflowAt (!t) T : Int) + (pairedHeavy (!t) T).length := by
  have r := rimCount p (W:=core (!t)) (fun _ m => m)
  have l : (core (!t)).length = 64 := by cases t <;> rfl
  rw [l] at r
  have d : ((core (!t)).filter fun x => U.count x == 1).length ≤
      (U.filter (singleCore (!t) U)).length := by
    apply subLen ((endpoints (!t)).2.2.2.2.2.2.1.filter _)
    intro x i
    obtain ⟨m,c⟩ := List.mem_filter.mp i
    simp at c
    exact List.mem_filter.mpr ⟨List.count_pos_iff.mp (by omega),by simp [singleCore,m,c]⟩
  have b := manyCompleted p cost
  have c := heavySize p cost
  have e := massBalance q same z
  unfold Rim.load overflowAt
  omega

theorem paired76 (s : Stable F T e a) (n : F.length = 76) :
    6*X F ≤ 168 + (pairedHeavy true T).length ∧
    6*X T ≤ 166 + (pairedHeavy false F).length ∧
    (Rim.load false F = 96 →
      6*X F ≤ 164 + (pairedHeavy true T).length ∧
      6*X T ≤ 164 + (pairedHeavy false F).length) := by
  obtain ⟨U,V,p,q,u,v⟩ := Pieces.both s
  have f := pairedPressure p q s.minimum s.sameLength.symm v
  have g := pairedPressure q p (s.sameLength.symm ▸ s.minimum) s.sameLength u
  have r := (Peak.symmetric s n).2.2.2.2.1
  obtain ⟨i,j,_⟩ := Island.ordinaryCount s n
  simp only [Island.threePairs,List.mem_cons,Prod.mk.injEq,List.not_mem_nil,or_false] at i
  simp only [Bool.not_false,Bool.not_true,s.sameLength] at f g
  omega

#print axioms pairedPressure
#print axioms paired76
end MC.Reverse.Label
