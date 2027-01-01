import Dichotomy75
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 2000000
attribute [local irreducible] core
variable {t : Bool} {gs : List Gate} {h : Mask}

theorem boundaryMate {g : Gate} (hb : h ∉ core t) (oh : oddMask h = true)
    (c : Short.charge (core t) oddMask g = 0) (m : h ∈ eqn g) :
    ∃ b ∈ core t, ∃ e, oddMask e = false ∧ (eqn g).Perm [h,b,e] := by
  have odd : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  have aux {a b e : Mask} (p : (eqn g).Perm [a,b,e]) (o : oddMask e = false)
      (l : a ∈ core t ∨ b ∈ core t) : ∃ b ∈ core t, ∃ e, oddMask e = false ∧ (eqn g).Perm [h,b,e] := by
    have x := p.mem_iff.mp m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at x
    rcases x with eq|eq|eq
    · subst a;exact ⟨b,l.resolve_left hb,e,o,p⟩
    · subst b;exact ⟨a,l.resolve_right hb,e,o,p.trans (.swap _ _ _)⟩
    rw [eq,o] at oh;contradiction
  cases a : oddMask g.1 <;> cases b : oddMask g.2 <;> simp [a,b] at odd
  · simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with e|e|e <;> rw [e] at oh <;> simp_all only [Bool.false_eq_true]
  · apply aux (a:=g.2) (b:=val g) (e:=g.1)
      ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))) a
    apply Classical.or_iff_not_imp_left.mpr;simpa [Short.charge,a,b,fee] using c
  · apply aux (a:=g.1) (b:=val g) (e:=g.2) (.cons _ (.swap _ _ _)) b
    apply Classical.or_iff_not_imp_left.mpr;simpa [Short.charge,a,b,fee] using c
  apply aux (a:=g.1) (b:=g.2) (e:=val g) (.refl _) odd
  apply Classical.or_iff_not_imp_left.mpr;simpa [Short.charge,a,b,fee] using c

theorem byGate (wf : wellFormed gs) (fr : Fresh gs) (hb : h ∉ core t) (oh : oddMask h = true)
    (L : Word) (cover : ∀ g ∈ gs, h ∈ eqn g →
      ∃ b ∈ core t, ∃ e ∈ L, oddMask e = false ∧ (eqn g).Perm [h,b,e]) :
    degreeAt gs h ≤ L.length := by
  induction gs generalizing L with
  | nil => exact Nat.zero_le _
  | cons g gs ih =>
    have w := (wf_cons.mp wf).2
    simp only [degreeAt,List.flatMap_cons,List.count_append]
    by_cases j : h ∈ eqn g
    · obtain ⟨b,mb,e,me,oe,p⟩ := cover _ List.mem_cons_self j
      have v := ih w fr.2 (L.erase e) (by
        intro k i u
        obtain ⟨d,md,f,mf,of',q⟩ := cover k (List.mem_cons_of_mem _ i) u
        refine ⟨d,md,f,(List.mem_erase_of_ne ?_).mpr mf,of',q⟩
        rintro rfl
        have same := (eqn_xor p).symm.trans (eqn_xor q)
        have bc : b = d := by bv_decide
        rw [bc] at p
        exact fr.1 (allWires w i (q.mem_iff.mpr (p.mem_iff.mp (by simp [eqn])))))
      have ne : e ≠ h := by rintro rfl;rw [oe] at oh;contradiction
      have bn : b ≠ h := fun eq => hb (eq ▸ mb)
      have cost : (eqn g).count h = 1 := by rw [p.count_eq];simp [ne,bn]
      rw [cost]
      unfold degreeAt at v
      rw [List.length_erase_of_mem me] at v
      have := List.length_pos_of_mem me
      omega
    rw [List.count_eq_zero_of_not_mem j,Nat.zero_add]
    exact ih w fr.2 L (fun k i => cover k (List.mem_cons_of_mem _ i))

theorem contactFloor (ok : Run t gs) (fr : Fresh gs) (use : NoLeaf t gs)
    (no : HH t gs = 0) (m : h ∈ helpers t gs) :
    3 ≤ rCount t gs h + uCount t gs h := by
  obtain ⟨hb,oh⟩ := helperOk m
  have min := use h (List.mem_filter.mp m).1 hb
  have existsGate : h ∈ gs.map val := (List.mem_filter.mp (List.mem_filter.mp m).1).1
  have c {g : Gate} (i : g ∈ gs) : Short.charge (core t) oddMask g = 0 := by
    have aux {z : Nat} {V : List Nat} (k : z ∈ V) : z ≤ V.sum := by
      induction V with
      | nil => contradiction
      | cons x V ih =>
        rw [List.sum_cons]
        rcases List.mem_cons.mp k with rfl | k
        · omega
        specialize ih k;omega
    have le := aux (List.mem_map_of_mem (f:=Short.charge (core t) oddMask) i)
    unfold HH hh at no
    omega
  have max := byGate ok.1 fr hb oh (repLinks t gs h ++ missLinks t gs h) (by
    intro g i j
    obtain ⟨b,mb,e,o,p⟩ := boundaryMate hb oh (c i) j
    have ev := evenMem t (allWires ok.1 i (p.mem_iff.mpr (by simp))) o
    have touch : Touch gs (core t) h e := ⟨b,mb,g,i,p⟩
    refine ⟨b,mb,e,List.mem_append.mpr ?_,o,p⟩
    by_cases l : e ∈ listed t gs
    · exact .inl (linkMem.mpr ⟨l,touch⟩)
    exact .inr (linkMem.mpr ⟨List.mem_filter.mpr ⟨ev,by simp [l]⟩,touch⟩))
  rw [Matching.byRole,List.length_append] at max
  have := List.count_pos_iff.mpr existsGate
  unfold rCount uCount;omega
end MC.Lane
