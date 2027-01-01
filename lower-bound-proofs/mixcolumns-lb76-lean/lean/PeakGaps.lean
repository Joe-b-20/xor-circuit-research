import PeakLimits
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 4500000
variable {gs : List Gate} {x y z h e v : Mask} {g : Gate}

theorem bound (c : Case gs) :
    let j := (shadow gs).length
    let t := shortage gs
    let m := (gaps gs).length
    m < 18 ∧ (0 < j → t ≤ 1 ∧ m < 12) ∧ (2 ≤ j → t = 0 ∧ m < 4) ∧
      (0 < j → 0 < t → m < 8 ∧ (sat gs < 4 → m < 6)) := by
  have l := limit c
  rw [demand,if_neg (not_not.mpr (short c))] at l
  dsimp only
  split at l <;> try omega
  split at l <;> try omega
  split at l
  · split at l <;> omega
  split at l <;> try omega
  split at l <;> omega

theorem largeBlock (c : Case gs) (i : h ∈ shadow gs) :
    1 ≤ uCount true gs h ∧ (shortage gs = 0 → 2 ≤ uCount true gs h) := by
  have p := ((bound c).2.1 (List.length_pos_of_mem i)).1
  obtain ⟨a,b⟩ := List.mem_filter.mp i
  have w := (thinFacts gs (helpers true gs)).2.2 h a
  rw [thin,if_pos (of_decide_eq_true b)] at w
  unfold shortage stat at *
  omega

/-- Conditions used by the charge argument. No prescribed gate count. -/
structure Region (gs : List Gate) : Prop where
  ok : Run true gs
  fr : Fresh gs
  near : ∀ x ∈ wires gs, oddMask x = false → Near x 4
  nonempty : ∀ h ∈ shadow gs, 0 < uCount true gs h
  tight : ∀ h ∈ shadow gs, ∀ y ∈ shadow gs, h ≠ y →
    (gaps gs).length < 6 * min (uCount true gs h) (uCount true gs y)

theorem region (c : Case gs) : Region gs := by
  refine ⟨c.ok,c.fr,fun _ m o => even c m o,fun _ i => (largeBlock c i).1,?_⟩
  intro h i y j hj
  have sz : 2 ≤ (shadow gs).length := subLen (xs:=[h,y]) (by simp [hj]) (by simp [i,j])
  have := (bound c).2.2.1 sz
  have := (largeBlock c i).1
  have := (largeBlock c j).1
  omega

theorem nearZero : Near 0 2 := by
  have a : (1 : Mask) ∈ core true := by decide +kernel
  have b := (atom a).add (atom a)
  rw [BitVec.xor_self] at b
  exact b

theorem linked (w : x = y ∨ Five.Link true gs x y) : Near (x ^^^ y) 2 := by
  rcases w with rfl|⟨j,_,⟨a,ma,_,_,p⟩,b,mb,_,_,q⟩
  · rw [BitVec.xor_self];exact nearZero
  have k := eqn_xor p
  have r := eqn_xor q
  rw [show x ^^^ y = a ^^^ b by bv_decide]
  exact (atom ma).add (atom mb)

theorem absentNear (c : Region gs) (m : x ∈ absent true gs) : Near x 4 := by
  have i := List.mem_filter.mp (List.mem_filter.mp m).1
  exact c.near x (List.mem_append.mpr (.inl i.1)) (by simpa using i.2)

theorem chargeForm (p : (eqn g).Perm [x,y,z]) :
    chargeOf g = shade x ^^^ (shade y ^^^ shade z) := by
  rw [chargeOf,xx_perm (p.map shade)];simp [xx]

theorem noPair (a : Near x 4) (b : Near y 4) (nz : debt x y ≠ 0) : ¬Near (x ^^^ y) 2 := by
  intro k
  have u := smallLaw a b k (by decide) (by decide) (by decide) (by decide) rfl
  apply nz
  unfold debt
  rw [← u];bv_decide

theorem noShort (a : Near x 4) (d : Near (x ^^^ y) 4)
    (nz : debt x y ≠ 0) : ¬Near y 2 := by
  intro k
  have u := smallLaw a k d (by decide) (by decide) (by decide) (by decide) rfl
  apply nz
  unfold debt
  rw [← u];bv_decide

theorem debtSym (x y : Mask) : debt x y = debt y x := by
  unfold debt;rw [BitVec.xor_comm y x];ac_rfl

def Owed (gs : List Gate) (v : Mask) (p : Mask × Mask) : Prop :=
  p ∈ gaps gs ∧ debt p.1 p.2 = v

theorem owed (c : Region gs) (a : x ∈ absent true gs) (b : y ∈ absent true gs)
    (k : debt x y = v) (n : v ≠ 0) : Owed gs v (x,y) := by
  have u := noPair (absentNear c a) (absentNear c b) (k ▸ n)
  exact ⟨(holeMem ((evenND c.fr).filter _)).mpr
    ⟨a,b,fun w => u (linked (gs:=gs) (.inl w)),fun w => u (linked (.inr w))⟩,k⟩

theorem swapOwed (c : Region gs) (m : Owed gs v (x,y)) : Owed gs v (y,x) := by
  have d : (absent true gs).Nodup := (evenND c.fr).filter _
  obtain ⟨a,b,r,t⟩ := (holeMem d).mp m.1
  exact ⟨(holeMem d).mpr ⟨b,a,Ne.symm r,fun q => t q.sym⟩,(debtSym y x).trans m.2⟩

theorem differ (c : Region gs) (m : Owed gs v (x,y)) : x ≠ y :=
  ((holeMem (Q:=absent true gs) ((evenND c.fr).filter _)).mp m.1).2.2.1

structure Invoice (gs : List Gate) (v : Mask) (L : List (Mask × Mask)) : Prop where
  nd : L.Nodup
  due : ∀ p ∈ L, Owed gs v p
  size : 6 ≤ L.length ∨ ∃ h ∈ shadow gs, L.length = 2*uCount true gs h ∧
    ∀ p ∈ L, p.1 ∈ missLinks true gs h ∨ p.2 ∈ missLinks true gs h

def Charged (gs : List Gate) (v : Mask) := ∃ L, Invoice gs v L

theorem triangle (c : Region gs) (p : (eqn g).Perm [x,y,z])
    (a : x ∈ absent true gs) (b : y ∈ absent true gs) (d : z ∈ absent true gs)
    (n : chargeOf g ≠ 0) : Charged gs (chargeOf g) := by
  have w := eqn_xor p
  have i := owed c a b (v:=chargeOf g) (by
    rw [debt,show x ^^^ y = z by bv_decide,chargeForm p];ac_rfl) n
  have j := owed c a d (v:=chargeOf g) (by
    rw [debt,show x ^^^ z = y by bv_decide,chargeForm p]) n
  have k := owed c b d (v:=chargeOf g) (by
    rw [debt,← w,chargeForm p];ac_rfl) n
  refine ⟨[(x,y),(y,x),(x,z),(z,x),(y,z),(z,y)],?_,?_,.inl (by simp)⟩
  · have s := differ c i
    have t := differ c j
    have r := differ c k
    simp [s,t,r,Ne.symm s,Ne.symm t,Ne.symm r]
  intro v m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl
  · exact i
  · exact swapOwed c i
  · exact j
  · exact swapOwed c j
  · exact k
  exact swapOwed c k

theorem star (c : Region gs) (i : h ∈ shadow gs)
    (p : ∀ x ∈ missLinks true gs h, Owed gs v (x,e)) : Charged gs v := by
  let W := missLinks true gs h
  have d : W.Nodup := ((evenND c.fr).filter _).filter _
  refine ⟨(W.map fun x => (x,e)) ++ (W.map fun x => (e,x)),?_,?_,.inr ⟨h,i,?_,?_⟩⟩
  · refine List.nodup_append.mpr ⟨d.map _ (fun a b n r => n (Prod.mk.inj r).1),
      d.map _ (fun a b n r => n (Prod.mk.inj r).2),?_⟩
    intro a j b k r
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp j
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp k
    exact differ c (p _ m) (Prod.mk.inj r).1
  · intro a ma
    rcases List.mem_append.mp ma with j|j
    · obtain ⟨x,m,rfl⟩ := List.mem_map.mp j
      exact p _ m
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp j
    exact swapOwed c (p _ m)
  · simp only [W,uCount,List.length_append,List.length_map];omega
  intro a ma
  rcases List.mem_append.mp ma with j|j
  · obtain ⟨x,m,rfl⟩ := List.mem_map.mp j;exact .inl m
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp j;exact .inr m
end
#print axioms MC.Peak.triangle
end MC.Peak
