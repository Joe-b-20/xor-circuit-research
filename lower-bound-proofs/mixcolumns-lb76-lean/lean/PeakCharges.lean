import PeakBlocks
namespace MC.Peak
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 4800000
variable {gs : List Gate} {x y z h e v : Mask} {g : Gate}

theorem contact (c : Region gs) (m : x ∈ missLinks true gs h) :
    ∃ a ∈ core true, h = a ^^^ x ∧ shade h = shade a ^^^ shade x := by
  obtain ⟨w,a,i,_,_,p⟩ := linkMem.mp m
  have d := eqn_xor p
  have nx := absentNear c w
  have nh : Near h 5 := d.symm ▸ (atom i).add nx
  exact ⟨a,i,d,(smallLaw (atom i) nx nh (by decide) (by decide) (by decide) (by decide) d.symm).symm⟩

theorem unlisted (i : x ∈ wires gs) (o : oddMask x = false) (n : ¬Near x 2) :
    x ∈ absent true gs := by
  have a : x ∉ listed true gs := fun j => n (pair j)
  exact List.mem_filter.mpr ⟨evenMem true i o,by simp [a]⟩

theorem oneSide (c : Region gs) (p : (eqn g).Perm [h,y,e])
    (i : h ∈ shadow gs) (b : Near y 3) (me : e ∈ wires gs) (oe : oddMask e = false)
    (n : chargeOf g ≠ 0) : Charged gs (chargeOf g) := by
  have ne := c.near _ me oe
  apply star (e:=e) c i
  intro x m
  obtain ⟨a,ma,w,r⟩ := contact c m
  have d := eqn_xor p
  have l : a ^^^ y = x ^^^ e := by bv_decide
  have t : Near (x ^^^ e) 4 := l ▸ (atom ma).add b
  have k := smallLaw (atom ma) b t (by decide) (by decide) (by decide) (by decide) l
  have q : debt x e = chargeOf g := by
    rw [debt,← k,chargeForm p,r];ac_rfl
  have mx := (linkMem.mp m).1
  exact owed c mx (unlisted me oe (noShort (absentNear c mx) t (q ▸ n))) q n

theorem bothSides (c : Region gs) (p : (eqn g).Perm [h,y,e]) (i : h ∈ shadow gs)
    (j : y ∈ shadow gs) (me : e ∈ wires gs) (oe : oddMask e = false)
    (n : chargeOf g ≠ 0) : Charged gs (chargeOf g) := by
  have ne := c.near _ me oe
  by_cases by3 : Near y 3
  · exact oneSide c p i by3 me oe n
  by_cases bh3 : Near h 3
  · exact oneSide c (p.trans (.swap _ _ _)) j bh3 me oe n
  have d := eqn_xor p
  have cross (x) (m : x ∈ missLinks true gs h) (z) (l : z ∈ missLinks true gs y) :
      ¬ (x = z ∨ Five.Link true gs x z) := by
    intro r
    obtain ⟨a,ma,ha,ra⟩ := contact c m
    obtain ⟨b,mb,hb,rb⟩ := contact c l
    have nx := absentNear c (linkMem.mp m).1
    have nz := absentNear c (linkMem.mp l).1
    have ab := (atom ma).add (atom mb)
    have xz := linked r
    have u := smallLaw nx nz xz (by decide) (by decide) (by decide) (by decide) rfl
    have w := smallLaw (atom ma) (atom mb) ab (by decide) (by decide) (by decide) (by decide) rfl
    have k := smallLaw ab xz ne (by decide) (by decide) (by decide) (by decide)
      (show (a ^^^ b) ^^^ (x ^^^ z) = e by bv_decide)
    apply n
    rw [chargeForm p,ra,rb,← k,← u,← w]
    bv_decide
  by_cases se : Near e 2
  · obtain ⟨z,mz⟩ := List.exists_mem_of_length_pos
      (show 0 < (missLinks true gs y).length from c.nonempty _ j)
    apply star (e:=z) c i
    intro x mx
    obtain ⟨a,ma,ha,ra⟩ := contact c mx
    obtain ⟨b,mb,hb,rb⟩ := contact c mz
    have ab := (atom ma).add (atom mb)
    have u : (a ^^^ b) ^^^ e = x ^^^ z := by bv_decide
    have t : Near (x ^^^ z) 4 := u ▸ ab.add se
    have k := smallLaw ab se t (by decide) (by decide) (by decide) (by decide) u
    have w := smallLaw (atom ma) (atom mb) ab (by decide) (by decide) (by decide) (by decide) rfl
    apply owed c (linkMem.mp mx).1 (linkMem.mp mz).1 _ n
    rw [debt,← k,← w,chargeForm p,ra,rb];ac_rfl
  exfalso
  apply apartBlocks c i j (unlisted me oe se) cross
  · intro x mx v
    obtain ⟨a,ma,ha,_⟩ := contact c mx
    apply by3
    rw [show y = a ^^^ (e ^^^ x) by bv_decide]
    exact (atom ma).add (linked v)
  intro x mx v
  obtain ⟨a,ma,ha,_⟩ := contact c mx
  apply bh3
  rw [show h = a ^^^ (e ^^^ x) by bv_decide]
  exact (atom ma).add (linked v)

theorem odds (c : Region gs) (i : g ∈ gs) (p : (eqn g).Perm [x,y,e])
    (a : oddMask x = true) (b : oddMask y = true) (o : oddMask e = false)
    (n : chargeOf g ≠ 0) : Charged gs (chargeOf g) := by
  have m := allWires c.ok.1 i
  have me := m (p.mem_iff.mpr (by simp : e ∈ [x,y,e]))
  have ne := c.near _ me o
  rcases oddCase (m (p.mem_iff.mpr (by simp))) a with u|u <;>
    rcases oddCase (m (p.mem_iff.mpr (by simp))) b with w|w
  · exact False.elim (n (quiet p u w ne (by decide) (by decide) (by decide) (by decide)))
  · exact oneSide c (p.trans (.swap _ _ _)) w u me o n
  · exact oneSide c p u w me o n
  exact bothSides c p u w me o n

theorem collect (c : Region gs) (i : g ∈ gs) (n : chargeOf g ≠ 0) : Charged gs (chargeOf g) := by
  have m := allWires c.ok.1 i
  have a := m (show g.1 ∈ eqn g by simp [eqn])
  have b := m (show g.2 ∈ eqn g by simp [eqn])
  have l := m (show val g ∈ eqn g by simp [eqn])
  have p : (eqn g).Perm [g.1,g.2,val g] := .refl _
  have o : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  cases r : oddMask g.1 <;> cases s : oddMask g.2 <;> rw [r,s] at o
  · have A := c.near _ a r
    have B := c.near _ b s
    have C := c.near _ l o
    exact triangle c p
      (unlisted a r fun d => n (quiet p d B C (by decide) (by decide) (by decide) (by decide)))
      (unlisted b s fun d => n (quiet p A d C (by decide) (by decide) (by decide) (by decide)))
      (unlisted l o fun d => n (quiet p A B d (by decide) (by decide) (by decide) (by decide))) n
  · exact odds c i ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _))) s o r n
  · exact odds c i (.cons _ (.swap _ _ _)) r o s n
  exact odds c i p r s o n
end
#print axioms MC.Peak.collect
end MC.Peak
