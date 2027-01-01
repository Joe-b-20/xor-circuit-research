import PairCharges
namespace MC.Lift
open MC.Short MC.Sharing MC.Innovations MC.Reverse
attribute [local irreducible] MC.Innovations.lab MC.Mark.unary MC.Sharing.pairs
set_option maxHeartbeats 5000000
noncomputable section
variable {t : Bool} {S : Word} {x y z : Mask} {gs : List Gate}

def color (t : Bool) (S : Word) (x : Mask) :=
  if oddMask x then tone t S x else ink t x

theorem onCore (S : Word) (a : x ∈ core t) : color t S x = lab t x := by
  rw [color,if_pos (boundary_odd _ _ a),tone,if_pos a]

theorem onEven (t : Bool) (a : x ∈ wires gs) (b : oddMask x = false) :
    good t (absent t gs) x := by
  by_cases i : x ∈ listed t gs
  · exact .inl (listedPair i)
  exact .inr (List.mem_filter.mpr ⟨evenMem t a b,by simp [i]⟩)

theorem mixed (a : oddMask x = true) (b : oddMask y = true) (c : oddMask z = false)
    (m : good t S z) (r : fee (core t) x y = 0) (u : x ^^^ y = z) :
    color t S x ^^^ color t S y ^^^ color t S z ∈ sums (fund t S) := by
  simp only [color,a,b,c,if_true,Bool.false_eq_true,if_false]
  simp [fee] at r
  by_cases i : x ∈ core t
  · rw [BitVec.xor_comm (tone t S x),show tone t S x = lab t x by rw [tone,if_pos i]]
    exact oddLaw i m ((BitVec.xor_comm y x).trans u)
  rw [show tone t S y = lab t y by rw [tone,if_pos (r i)]]
  exact oddLaw (r i) m u

theorem freeLaw (wf : wellFormed gs) {g : Gate} (a : g ∈ gs)
    (r : charge (core t) oddMask g = 0) :
    let C := color t (absent t gs)
    C g.1 ^^^ C g.2 ^^^ C (val g) ∈ sums (fund t (absent t gs)) := by
  obtain ⟨x,y⟩ := g
  have all := allWires wf a
  have p := onEven t (all (by simp [eqn] : x ∈ eqn (x,y)))
  have q := onEven t (all (by simp [eqn] : y ∈ eqn (x,y)))
  have v := onEven t (all (by simp [eqn,val] : x ^^^ y ∈ eqn (x,y)))
  dsimp only [val]
  cases i : oddMask x <;> cases j : oddMask y <;>
    simp only [charge,val,i,j,Bool.false_eq_true,if_true,if_false] at r
  · have k : oddMask (x ^^^ y) = false := by rw [odd_additive _ _,i,j];rfl
    simp only [color,i,j,k,Bool.false_eq_true,if_false]
    exact evenLaw (p i) (q j) (v k) rfl
  · have k : oddMask (x ^^^ y) = true := by rw [odd_additive _ _,i,j];rfl
    have e := mixed j k i (p i) r (by bv_decide)
    rw [BitVec.xor_comm _ (color _ _ x),← BitVec.xor_assoc] at e
    exact e
  · have k : oddMask (x ^^^ y) = true := by rw [odd_additive _ _,i,j];rfl
    have e := mixed i k j (q j) r (by bv_decide)
    rw [BitVec.xor_assoc,BitVec.xor_comm _ (color _ _ y),← BitVec.xor_assoc] at e
    exact e
  have k : oddMask (x ^^^ y) = false := by rw [odd_additive _ _,i,j];rfl
  exact mixed i j k (v k) r rfl

def extraSeeds (t : Bool) (S : Word) (G : List Gate) :=
  (G.filter fun g => decide (charge (core t) oddMask g ≠ 0)).map fun g => color t S (val g)

theorem seedSize (t : Bool) (S : Word) (G : List Gate) :
    (extraSeeds t S G).length ≤ hh (core t) oddMask G := by
  induction G with
  | nil => exact Nat.le_refl 0
  | cons g G ih =>
    simp only [extraSeeds,List.length_map,List.filter_cons,decide_eq_true_eq,
      hh,List.map_cons,List.sum_cons] at ih ⊢
    split <;> (try rw [List.length_cons]) <;> omega

theorem flowAll (wf : wellFormed gs) (t : Bool) :
    let S := absent t gs
    let B := fund t S ++ extraSeeds t S gs
    ∀ x ∈ wires gs, color t S x ∈ sums B := by
  let S := absent t gs
  let B := fund t S ++ extraSeeds t S gs
  have inc : sums (fund t S) ⊆ sums B := included fun _ i => memberSum (List.mem_append.mpr (.inl i))
  have flow (G : List Gate) (w : wellFormed G) (s : G ⊆ gs) :
      ∀ x ∈ wires G, color t S x ∈ sums B := by
    induction G with
    | nil =>
      intro x m
      have h : x ∈ core t := List.mem_append.mpr (.inl m)
      rw [onCore _ h,(facts t).1 x m];exact zero _
    | cons g G ih =>
      obtain ⟨mg,sub⟩ := List.cons_subset.mp s
      obtain ⟨⟨a,b⟩,u⟩ := wf_cons.mp w
      specialize ih u sub
      intro x m
      rcases List.mem_cons.mp m with rfl|p
      · by_cases r : charge (core t) oddMask g = 0
        · have z := add (add (ih _ a) (ih _ b)) (inc (freeLaw wf mg r))
          rw [← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor] at z
          exact z
        exact memberSum (List.mem_append.mpr (.inr (List.mem_map.mpr
          ⟨g,List.mem_filter.mpr ⟨mg,decide_eq_true r⟩,rfl⟩)))
      exact ih _ p
  exact flow gs wf (List.Subset.refl _)

theorem missingRank (ok : Run t gs) :
    let q := (absent t gs).length
    width t ≤ (Mark.limit t-1)*q + Mark.amount q + hh (core t) oddMask gs := by
  let S := absent t gs
  let B := fund t S ++ extraSeeds t S gs
  obtain ⟨_,sp,w,nd,_⟩ := facts t
  have sub : sums ((special t).map (lab t)) ⊆ sums B := by
    apply included
    intro v hv
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp hv
    rw [← onCore S (sp _ m).1]
    exact flowAll ok.1 t x (ok.2 (sp _ m).1)
  have p := Sharing.length_le nd fun _ i => sub i
  rw [sumsize,sumsize,w] at p
  have le := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp p
  rw [show B = _ ++ _ from rfl,List.length_append] at le
  exact Nat.le_trans le (Nat.add_le_add (fundLen t S) (seedSize t S gs))

#print axioms MC.Lift.missingRank
end
end MC.Lift
