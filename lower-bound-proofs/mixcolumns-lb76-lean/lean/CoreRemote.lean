import CoreLocal
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 4700000
noncomputable section
open Classical
variable {gs : List Gate} {h i x y z e : Mask}

theorem fromAnchor (s : Outer gs) (p : At gs e h) :
    Shows e (asks e h) 6 := by
  obtain ⟨a,m,t,r⟩ := Bridge.touch p
  rw [r,show e = h ^^^ a by bv_decide]
  exact (exactShade (nearFive s p.1) (by decide)).add (exactShade (atom m) (by decide))

theorem farSide (s : Outer gs) (m : e ∈ far gs) (w : x ^^^ y = e) (a : x ∈ shadow gs)
    (b : Near y 3) : Shows e (shade x ^^^ shade y) 6 := by
  by_cases f : Free gs x
  · obtain ⟨h,p⟩ := anchorFar s m (freeFacts s f).2.2.2.1
    obtain ⟨u,k,t,r⟩ := Bridge.touch p
    have v : y ^^^ u = x ^^^ h := by bv_decide
    have n : Near (x ^^^ h) 4 := v ▸ b.add (atom k)
    have q := smallLaw b (atom k) n (by decide) (by decide) (by decide) (by decide) v
    have d := shadowSync s a p.1 n
    unfold debt at d
    rw [show shade x ^^^ shade y = asks e h by rw [r]; bv_decide]
    exact fromAnchor s p
  have p := attached s a m f
  have d : shade x ^^^ shade y = asks e x := by rw [asks,show x ^^^ e = y by bv_decide]
  rw [d];exact fromAnchor s p

theorem farOdds (s : Outer gs) (m : e ∈ far gs) (w : x ^^^ y = e)
    (mx : x ∈ wires gs) (ox : oddMask x = true) (my : y ∈ wires gs) (oy : oddMask y = true) :
    Shows e (shade x ^^^ shade y) 6 := by
  rcases oddCase mx ox with a|a <;> rcases oddCase my oy with b|b
  · exact w ▸ (exactShade a (by decide)).add (exactShade b (by decide))
  · rw [BitVec.xor_comm];exact farSide s m ((BitVec.xor_comm _ _).trans w) b a
  · exact farSide s m w a b
  by_cases r : Free gs x
  · by_cases t : Free gs y
    · have d := solo s r t
      have h : e = 0 := by bv_decide
      exact ((away m).2.1 (h.symm ▸ nearZero.le (by decide))).elim
    have p := attached s b m t
    rw [BitVec.xor_comm,show shade y ^^^ shade x = asks e y by
      rw [asks,show y ^^^ e = x by bv_decide]]
    exact fromAnchor s p
  have p := attached s a m r
  rw [show shade x ^^^ shade y = asks e x by rw [asks,show x ^^^ e = y by bv_decide]]
  exact fromAnchor s p

theorem shorten (w : x ^^^ y = e) (a : Near x 4) (b : Near y 4)
    (c : Near z 4) (d : Near (e ^^^ z) 2) (p : Near (x ^^^ z) 2) :
    Shows e (shade x ^^^ shade y) 6 := by
  have i := smallLaw a c p (by decide) (by decide) (by decide) (by decide) rfl
  have j := smallLaw p d b (by decide) (by decide) (by decide) (by decide)
    (show (x ^^^ z) ^^^ (e ^^^ z) = y by bv_decide)
  have k := (exactShade c (by decide)).add (exactShade d (by decide))
  rw [show z ^^^ (e ^^^ z) = e by bv_decide,show shade z ^^^ shade (e ^^^ z) = shade x ^^^ shade y by bv_decide] at k
  exact k

theorem farEvens (s : Outer gs) (m : e ∈ far gs) (w : x ^^^ y = e)
    (mx : x ∈ wires gs) (ox : oddMask x = false) (my : y ∈ wires gs) (oy : oddMask y = false)
    (a : Near x 4) (b : Near y 4) : Shows e (shade x ^^^ shade y) 6 := by
  by_cases u : Near x 2
  · exact w ▸ (exactShade u (by decide)).add (exactShade b (by decide))
  by_cases v : Near y 2
  · exact w ▸ (exactShade a (by decide)).add (exactShade v (by decide))
  have r := onClose mx ox a u
  have t := onClose my oy b v
  have k : ApartAt x y := fun p => ((away m).2.1 (w ▸ p)).elim
  have l := singleCut (gs:=gs) (shortND s) shortInfo r t k
  obtain ⟨h,i⟩ := anchorFar s m ((costs s).big l).2.1
  obtain ⟨c,mc,g,_⟩ := Bridge.touch i
  obtain ⟨z,j⟩ := List.exists_mem_of_length_pos (hasPatch s i.1).1
  obtain ⟨nz,d,md,f,_⟩ := patchInfo j
  have ez : Near (e ^^^ z) 2 := by
    rw [show e ^^^ z = c ^^^ d by bv_decide]
    exact (atom mc).add (atom md)
  rcases reaches s r t (patchClose _ _ j) k with p|p
  · exact shorten w a b nz ez (linked p)
  rw [BitVec.xor_comm]
  exact shorten ((BitVec.xor_comm _ _).trans w) b a nz ez (linked p)
end
#print axioms MC.Island.farEvens
#print axioms MC.Island.farOdds
end MC.Island
