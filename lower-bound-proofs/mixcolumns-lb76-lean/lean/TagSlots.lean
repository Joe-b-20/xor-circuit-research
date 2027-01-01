import Tag76
namespace MC.Reverse.Label
open MC.Short MC.Sharing MC.Dual MC.Matching
set_option maxHeartbeats 3800000
set_option maxRecDepth 12000
variable {t : Bool} {F T G : List Gate} {U V W : Word} {d : Vector} {x : Mask} {e a : Int}

def triples (F : List Gate) := ((wires F).filter ev).filter fun x => degreeAt F x == 3

theorem sixteen (s : Stable F T e a) (n : F.length = 76)
    (b : Rim.load false F = 96) (hi : X F = 30) :
    (triples F).length = 16 := by
  obtain ⟨U,V,p,q,u,v⟩ := Pieces.both s
  have c := massBalance (t:=false) q s.sameLength.symm v
  have r := (balanced76 s n b hi).1
  have sum : mass false F ev = (triples F).length := by
    unfold mass triples
    generalize hm : (wires F).filter ev = L
    have bound : ∀ x ∈ L, degreeAt F x ≤ 3 ∧ x ∉ core false := by
      subst L
      intro x i
      obtain ⟨m,j⟩ := List.mem_filter.mp i
      have o : oddMask x = false := by simpa [ev] using j
      exact ⟨r x m o,fun k => by rw [boundary_odd false _ k] at o;contradiction⟩
    clear hm
    induction L with
    | nil => simp
    | cons x L ih =>
      specialize ih (fun _ m => bound _ (List.mem_cons_of_mem _ m))
      obtain ⟨lo,o⟩ := bound x List.mem_cons_self
      rw [List.map_cons,List.sum_cons,List.filter_cons,ih,weight,if_neg o]
      by_cases d : degreeAt F x = 3
      · simp [d,Nat.add_comm]
      have l : degreeAt F x - 2 = 0 := by omega
      simp [l,d]
  omega

theorem exactSlots (s : Stable F T e a) (n : F.length = 76)
    (b : Rim.load false F = 96) (hi : X F = 30)
    (p : Duality false F T U) (i : x ∈ triples F) :
    ((tags x F U).filter (singleCore true U)).length = 2 := by
  let D := singleCore true U
  let W := (wires F).filter ev
  let f (x : Mask) := ((tags x F U).filter D).length
  let g (x : Mask) := if degreeAt F x = 3 then 2 else 0
  have h : ∀ x ∈ W, f x ≤ g x := by
    intro x j
    obtain ⟨m,o⟩ := List.mem_filter.mp j
    have y : oddMask x = false := by simpa [ev] using o
    have lim := (balanced76 s n b hi).1 x m y
    have out : x ∉ core false := fun k => by rw [boundary_odd false _ k] at y;contradiction
    obtain ⟨l,z,u⟩ := atWire p.recd (proper p.ok s.minimum) x
    rw [away out] at z
    have k := paid true z u
    rw [l] at k
    unfold f D g
    split <;> omega
  have count : (W.map g).sum = 32 := by
    have m (L : Word) : (L.map g).sum = 2*(L.filter fun x => degreeAt F x == 3).length := by
      induction L with
      | nil => simp
      | cons y L ih =>
        rw [List.map_cons,List.sum_cons,List.filter_cons,ih]
        unfold g
        by_cases d : degreeAt F y = 3 <;> simp [d] <;> omega
    rw [m]
    change 2 * (triples F).length = _
    rw [sixteen s n b hi]
  have lb : 32 ≤ (W.map f).sum := by
    have cv : (U.filter D).length ≤ (W.map f).sum := cover _ p.recd (evenCover p.ok)
    have r := rimCount p (W:=core (!false)) (fun _ m => m)
    have l : (core (!false)).length = 64 := by rfl
    rw [l] at r
    have d : ((core (!false)).filter fun x => U.count x == 1).length ≤
        (U.filter D).length := by
      apply subLen ((endpoints (!false)).2.2.2.2.2.2.1.filter _)
      intro x i
      obtain ⟨m,c⟩ := List.mem_filter.mp i
      simp at c
      exact List.mem_filter.mpr ⟨List.count_pos_iff.mp (by omega),by simp [D,singleCore,Bool.not_false] at m ⊢;exact ⟨m,c⟩⟩
    have bal := (Peak.symmetric s n).2.2.2.2.1
    have ceiling := Island.transpose96 s n
    change Rim.load true T ≤ (64:Nat) + (((core (!false)).filter fun x => U.count x == 1).length : Int) + 2 * (overflowAt true T : Int) at r
    omega
  have sat (L : Word) (k : ∀ x ∈ L, f x ≤ g x) :
      (L.map f).sum ≤ (L.map g).sum ∧
      ((L.map g).sum ≤ (L.map f).sum → ∀ x ∈ L, f x = g x) := by
    induction L with
    | nil => simp
    | cons y L ih =>
      obtain ⟨le,m⟩ := ih (fun _ j => k _ (List.mem_cons_of_mem _ j))
      have a := k y List.mem_cons_self
      simp only [List.map_cons,List.sum_cons]
      refine ⟨by omega,?_⟩
      intro bd z j
      rcases List.mem_cons.mp j with rfl|j
      · omega
      exact m (by omega) _ j
  obtain ⟨j,d⟩ := List.mem_filter.mp i
  have o := (sat W h).2 (by omega) x j
  change f x = 2
  rw [o]
  simp [g,beq_iff_eq.mp d]


/-- A saturated triple gives a pair of distinct boundary masks and
their XOR, all realized as labels in the transpose history. -/
theorem tripleWitness (s : Stable F T e a) (n : F.length = 76)
    (b : Rim.load false F = 96) (hi : X F = 30)
    (p : Duality false F T U) (i : x ∈ triples F) :
    ∃ y ∈ core true, ∃ z ∈ core true, y ≠ z ∧ U.count y = 1 ∧ U.count z = 1 ∧
      y ^^^ z ∈ wires T ∧ 3 ≤ degreeAt T (y ^^^ z) ∧
      (tags x F U).Perm [y,z,y ^^^ z] := by
  obtain ⟨m,d⟩ := List.mem_filter.mp i
  have o : oddMask x = false := by simpa [ev] using (List.mem_filter.mp m).2
  have out : x ∉ core false := fun j => by rw [boundary_odd false _ j] at o;contradiction
  obtain ⟨l,z,u⟩ := atWire p.recd (proper p.ok s.minimum) x
  rw [away out] at z
  rw [beq_iff_eq.mp d] at l
  have r := exactSlots s n b hi p i
  generalize tags x F U = L at *
  let D := singleCore true U
  have aux (y w v : Mask) (pr : L.Perm [y,w,v]) (j : D y = true) (k : D w = true)
      (h : y ^^^ w = v) :
      ∃ y ∈ core true, ∃ z ∈ core true, y ≠ z ∧ U.count y = 1 ∧ U.count z = 1 ∧
        y ^^^ z ∈ wires T ∧ 3 ≤ degreeAt T (y ^^^ z) ∧ L.Perm [y,z,y ^^^ z] := by
    simp [D,singleCore] at j k
    subst v
    have ne : y ≠ w := by
      intro eq
      subst w
      have c := u y
      rw [pr.count_eq] at c
      simp [List.count_cons,j.2] at c
    have a : 0 < U.count (y ^^^ w) :=
      Nat.lt_of_lt_of_le (List.count_pos_iff.mpr (pr.mem_iff.mpr (by simp))) (u _)
    refine ⟨y,j.1,w,k.1,ne,j.2,k.2,p.inside (List.count_pos_iff.mp a),?_,pr⟩
    have out : y ^^^ w ∉ core true := by
      intro t
      have := boundary_odd _ _ t
      simp [odd_additive _ _,boundary_odd _ _ j.1,boundary_odd _ _ k.1] at this
    rw [p.count,weight,Bool.not_false,if_neg out] at a
    omega
  match L with
  | [y,w,v] =>
    change ([y,w,v].filter D).length = 2 at r
    simp [xx] at z
    by_cases j : D y = true
    · by_cases k : D w = true
      · exact aux y w v (.refl _) j k (by bv_decide)
      have t : D v = true := by cases h : D v <;> simp [j,k,h] at *
      exact aux y v w (.cons y (.swap _ _ _)) j t (by bv_decide)
    have t : D w = true ∧ D v = true := by
      cases h : D w <;> cases q : D v <;> simp [j,q,h] at *
    exact aux w v y ((List.Perm.swap _ _ _).trans (.cons w (.swap _ _ _))) t.1 t.2 (by bv_decide)
  | [] | [_] | [_,_] | _::_::_::_::L => simp at l

#print axioms exactSlots
#print axioms tripleWitness
end MC.Reverse.Label
