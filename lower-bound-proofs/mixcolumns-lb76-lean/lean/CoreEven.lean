import CoreActive
import CoreFan
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge MC.Innovations
set_option maxHeartbeats 5100000
noncomputable section
open Classical
variable {gs : List Gate} {x y z v : Mask} {g : Gate}

def AllShort (gs : List Gate) := ∀ x ∈ wires gs, oddMask x = false → Near x 4

theorem allShort (d : (far gs).length = 0) : AllShort gs := by
  intro x i o
  apply Classical.byContradiction
  intro k
  have m : x ∈ far gs := List.mem_filter.mpr ⟨Peak.unlisted i o
    (fun s => k (s.le (by decide))),by simp [k]⟩
  have := List.length_pos_of_mem m
  omega

theorem atShort (p : AllShort gs) (x) (m : x ∈ absent true gs) : Near x 4 := by
  obtain ⟨w,_⟩ := List.mem_filter.mp (List.mem_filter.mp m).1
  exact p x (List.mem_append.mpr (.inl w)) (Reverse.unlisted m).1

theorem other (i : x ∈ absent true gs) (j : x ∉ Ten.active gs) : x ∈ outsiders gs := by
  apply List.mem_filter.mpr
  have u : neighbors true gs x = [] := Classical.byContradiction (fun n => j (List.mem_filter.mpr ⟨i,decide_eq_true n⟩))
  exact ⟨i,by simp [u]⟩

theorem evenShape (wf : wellFormed gs) (fr : Fresh gs) (m : g ∈ gs)
    (a : oddMask g.1 = false) (d : oddMask g.2 = false)
    (u : Near g.1 4) (r : Near g.2 4) (s : Near (val g) 4)
    (n : chargeOf g ≠ 0) :
    (∃ h ∈ outsiders gs, ∃ A, Blade gs h (chargeOf g) A) ∧
      3 ≤ (absent true gs).length ∧
      (AllShort gs → 4*(absent true gs).length ≤ (gaps gs).length + 6) := by
  have inc := allWires wf m
  have p : (eqn g).Perm [g.1,g.2,val g] := .refl _
  have o : oddMask (val g) = false := by rw [show oddMask (val g) = _ from odd_additive _ _,a,d];rfl
  have i := Peak.unlisted (inc (by simp [eqn])) a (fun k =>
    n (quiet p k r s (by decide) (by decide) (by decide) (by decide)))
  have j := Peak.unlisted (inc (by simp [eqn])) d (fun k =>
    n (quiet p u k s (by decide) (by decide) (by decide) (by decide)))
  have l := Peak.unlisted (inc (by simp [eqn])) o (fun k =>
    n (quiet p u r k (by decide) (by decide) (by decide) (by decide)))
  have e := eqn_xor p
  have xy : debt g.1 g.2 ≠ 0 := by
    rw [debt,show g.1 ^^^ g.2 = val g by bv_decide];rw [chargeForm p] at n;bv_decide
  have xz : debt g.1 (val g) ≠ 0 := by
    rw [debt,show g.1 ^^^ val g = g.2 by bv_decide];rw [chargeForm p] at n;exact n
  have yz : debt g.2 (val g) ≠ 0 := by
    rw [debt,← e];rw [chargeForm p] at n;bv_decide
  refine ⟨?_,?_,fun t => threeSpread (aND fr) (atShort t) i j l xy xz yz⟩
  · by_cases b : g.1 ∈ Ten.active gs
    · by_cases k : g.2 ∈ Ten.active gs
      · have no : val g ∉ Ten.active gs := by
          intro w
          have z := activeZero wf fr b k w e
          rw [chargeForm p] at n; bv_decide
        exact ⟨_,other l no,_,blade (p.trans ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))) u r i j n⟩
      exact ⟨_,other j k,_,blade (p.trans (.swap _ _ _)) u s i l n⟩
    exact ⟨_,other i b,_,blade p r s j l n⟩
  have k {x y : Mask} (a : Near x 4) (b : Near y 4) (v : debt x y ≠ 0) : x ≠ y :=
    fun t => noPair a b v (linked (gs:=gs) (.inl t))
  exact subLen (xs:=[g.1,g.2,val g]) (by simp [k u r xy,k u s xz,k r s yz]) (by simp [i,j,l])

theorem freshCharge (ok : Run true gs) (L : Word) (k : L.length < 3) :
    ∃ g ∈ gs, chargeOf g ≠ 0 ∧ chargeOf g ∉ L := by
  apply Classical.byContradiction;intro v
  apply Nat.not_le_of_gt k
  apply rank ok
  intro g i
  by_cases a : chargeOf g = 0
  · rw [a];exact zero _
  exact memberSum (Classical.byContradiction (fun n => v ⟨g,i,a,n⟩))

theorem forceFan (ok : Run true gs) (fr : Fresh gs) (p : AllShort gs)
    (j : (shadow gs).length = 0) (k : (outsiders gs).length = 1) :
    30 ≤ (gaps gs).length := by
  obtain ⟨h,e⟩ := List.length_eq_one_iff.mp k
  have od {x} (i : x ∈ wires gs) (a : oddMask x = true) : Near x 3 :=
    (oddCase i a).resolve_right fun t => by have := List.length_pos_of_mem t;omega
  have shape (g) (i : g ∈ gs) (n : chargeOf g ≠ 0) : ∃ A, Blade gs h (chargeOf g) A := by
    have inc := allWires ok.1 i
    have a := inc (show g.1 ∈ eqn g by simp [eqn])
    have b := inc (show g.2 ∈ eqn g by simp [eqn])
    have c := inc (show val g ∈ eqn g by simp [eqn])
    have f : (eqn g).Perm [g.1,g.2,val g] := .refl _
    have o : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
    cases r : oddMask g.1 <;> cases s : oddMask g.2 <;> rw [r,s] at o
    · obtain ⟨v,m,t⟩ := (evenShape ok.1 fr i r s (p _ a r) (p _ b s) (p _ c o) n).1
      rw [e,List.mem_singleton] at m
      exact m ▸ t
    · exact False.elim (n (quiet f (p _ a r) (od b s) (od c o) (by decide) (by decide) (by decide) (by decide)))
    · exact False.elim (n (quiet f (od a r) (p _ b s) (od c o) (by decide) (by decide) (by decide) (by decide)))
    exact False.elim (n (quiet f (od a r) (od b s) (p _ c o) (by decide) (by decide) (by decide) (by decide)))
  obtain ⟨x,a,nx,_⟩ := freshCharge ok [] (by simp)
  obtain ⟨y,b,ny,t⟩ := freshCharge ok [chargeOf x] (by simp)
  obtain ⟨z,c,nz,l⟩ := freshCharge ok [chargeOf x,chargeOf y] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at t l
  obtain ⟨_,i⟩ := shape x a nx
  obtain ⟨_,u⟩ := shape y b ny
  obtain ⟨_,v⟩ := shape z c nz
  exact fan fr i u v (Ne.symm t) (Ne.symm l.1) (Ne.symm l.2)

/-- In the absence of long labels, no even-only equation can carry charge. -/
theorem evenQuiet (c : Top gs) (l : Least gs.length) (p : AllShort gs)
    (i : g ∈ gs) (a : oddMask g.1 = false) (b : oddMask g.2 = false) : chargeOf g = 0 := by
  apply Classical.byContradiction;intro n
  have inc := allWires c.ok.1 i
  have o : oddMask (val g) = (oddMask g.1 ^^ oddMask g.2) := odd_additive _ _
  rw [a,b] at o
  obtain ⟨⟨_,m,_⟩,k,w⟩ := evenShape c.ok.1 c.fr i a b (p _ (inc (by simp [eqn])) a)
    (p _ (inc (by simp [eqn])) b) (p _ (inc (by simp [eqn])) o) n
  have part := Ten.split gs
  have := List.length_pos_of_mem m
  obtain ⟨j,t,s⟩ := single (ledger c l) (by omega) k (w p)
  exact Nat.not_le_of_gt s (forceFan c.ok c.fr p j (by omega))
end
#print axioms MC.Island.evenQuiet
end MC.Island
