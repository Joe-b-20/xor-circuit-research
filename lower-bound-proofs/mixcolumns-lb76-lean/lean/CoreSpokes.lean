import CoreEven
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge MC.Innovations
set_option maxHeartbeats 5000000
noncomputable section
open Classical
variable {gs : List Gate} {h x y e v w : Mask} {g : Gate}

structure Stage (gs : List Gate) : Prop where
  c : Top gs
  l : Least gs.length
  p : AllShort gs

theorem oddForm (s : Stage gs) (i : g ∈ gs) (n : chargeOf g ≠ 0) :
    ∃ x y e, (eqn g).Perm [x,y,e] ∧ oddMask x = true ∧ oddMask y = true ∧
      oddMask e = false ∧ 1 ≤ Short.charge (core true) oddMask g := by
  have odd : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  have fee1 {x y e} (p : (eqn g).Perm [x,y,e]) (o : oddMask e = false) :
      1 ≤ fee (core true) x y := by
    have z := s.p _ (allWires s.c.ok.1 i (p.mem_iff.mpr (by simp))) o
    have k := eqn_xor p
    have a : x ∉ core true := by
      intro m
      have r : Near y 5 := (show y = x ^^^ e by bv_decide).symm ▸ (atom m).add z
      exact n (quiet p (atom m) r z (by decide) (by decide) (by decide) (by decide))
    have b : y ∉ core true := by
      intro m
      have r : Near x 5 := k.symm ▸ (atom m).add z
      exact n (quiet p r (atom m) z (by decide) (by decide) (by decide) (by decide))
    simp [fee,a,b]
  have p : (eqn g).Perm [g.1,g.2,val g] := .refl _
  cases a : oddMask g.1 <;> cases b : oddMask g.2 <;> rw [a,b] at odd
  · exact (n (evenQuiet s.c s.l s.p i a b)).elim
  · have t := p.trans ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))
    exact ⟨_,_,_,t,b,odd,a,by simpa [Short.charge,a,b] using fee1 t a⟩
  · have t := p.trans (.cons _ (.swap _ _ _))
    exact ⟨_,_,_,t,a,odd,b,by simpa [Short.charge,a,b] using fee1 t b⟩
  exact ⟨_,_,_,p,a,b,odd,by simpa [Short.charge,a,b] using fee1 p odd⟩

theorem hhThree (s : Stage gs) : 3 ≤ HH true gs := by
  let f := fun g : Gate => decide (chargeOf g ≠ 0)
  have u : 3 ≤ ((gs.filter f).map chargeOf).length := by
    apply rank s.c.ok
    intro g i
    by_cases n : chargeOf g = 0
    · rw [n];exact zero _
    exact memberSum (List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨i,decide_eq_true n⟩,rfl⟩)
  rw [List.length_map] at u
  have bound (L : List Gate) (a : L ⊆ gs) :
      (L.filter f).length ≤ hh (core true) oddMask L := by
    induction L with
    | nil => simp
    | cons g L ih =>
      obtain ⟨m,t⟩ := List.cons_subset.mp a
      specialize ih t
      simp only [hh,List.map_cons,List.sum_cons,List.filter_cons] at *
      split
      · rename_i r
        obtain ⟨_,_,_,_,_,_,_,k⟩ := oddForm s m (of_decide_eq_true r)
        rw [List.length_cons];omega
      omega
  have := bound gs (List.Subset.refl _)
  unfold HH;omega

structure Spoke (gs : List Gate) (h v : Mask) : Prop where
  mem : h ∈ shadow gs
  hard : ¬ Near h 3
  nz : v ≠ 0
  arm : ∃ x ∈ absent true gs, Near (h ^^^ x) 3 ∧ debt h x = v

structure Joint (gs : List Gate) (h y v : Mask) : Prop where
  left : h ∈ shadow gs
  right : y ∈ shadow gs
  a : ¬ Near h 3
  b : ¬ Near y 3
  nz : v ≠ 0
  ne : h ≠ y
  line : ∃ e ∈ wires gs, oddMask e = false ∧ h ^^^ y = e ∧ debt h y = v

theorem side (s : Stage gs) (i : g ∈ gs) (n : chargeOf g ≠ 0)
    (p : (eqn g).Perm [h,y,e]) (o : oddMask e = false)
    (m : h ∈ shadow gs) (a : ¬ Near h 3) (b : Near y 3) : Spoke gs h (chargeOf g) := by
  have me := allWires s.c.ok.1 i (p.mem_iff.mpr (by simp : e ∈ [h,y,e]))
  have w := eqn_xor p
  have d : h ^^^ e = y := by bv_decide
  have k := Peak.unlisted me o (fun t =>
    n (quiet p (show Near h 5 from w.symm ▸ b.add t) b t (by decide) (by decide) (by decide) (by decide)))
  exact ⟨m,a,n,e,k,d.symm ▸ b,by rw [debt,d,chargeForm p]⟩

theorem classify (s : Stage gs) (i : g ∈ gs) (n : chargeOf g ≠ 0) :
    (∃ h, Spoke gs h (chargeOf g)) ∨ ∃ h y, Joint gs h y (chargeOf g) := by
  obtain ⟨h,y,e,p,a,b,o,_⟩ := oddForm s i n
  have m := allWires s.c.ok.1 i
  have u := oddCase (m (p.mem_iff.mpr (by simp))) a
  have r := oddCase (m (p.mem_iff.mpr (by simp))) b
  have me := m (p.mem_iff.mpr (by simp : e ∈ [h,y,e]))
  by_cases k : Near h 3
  · have j : ¬ Near y 3 := fun w => n (quiet p k w (s.p e me o)
      (by decide) (by decide) (by decide) (by decide))
    exact .inl ⟨_,side s i n (p.trans (.swap _ _ _)) o (r.resolve_left j) j k⟩
  by_cases j : Near y 3
  · exact .inl ⟨_,side s i n p o (u.resolve_left k) k j⟩
  have eq := eqn_xor p
  have t : h ^^^ y = e := by bv_decide
  have q : debt h y = chargeOf g := by rw [debt,t,chargeForm p];ac_rfl
  have ne : h ≠ y := by
    rintro rfl
    have z := smallLaw nearZero nearZero nearZero (by decide) (by decide) (by decide)
      (by decide) (show (0:Mask) ^^^ 0 = 0 by decide)
    unfold debt at q
    rw [BitVec.xor_self] at q
    bv_decide
  exact .inr ⟨_,_,u.resolve_left k,r.resolve_left j,k,j,n,ne,e,me,o,t,q⟩
end
#print axioms MC.Island.hhThree
end MC.Island
