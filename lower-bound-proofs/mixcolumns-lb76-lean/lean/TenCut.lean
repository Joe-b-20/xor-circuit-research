import Ten
namespace MC.Ten
open MC.Short MC.Sharing MC.Reverse MC.Distance MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 2400000
variable {x y z : Mask} {gs : List Gate} {D : Word}

def shadow (gs : List Gate) :=
  (helpers true gs).filter fun h => decide (rCount true gs h = 0)
def outsiders (gs : List Gate) :=
  (absent true gs).filter fun x => !decide (neighbors true gs x ≠ [])
def active (gs : List Gate) := engaged true gs (absent true gs)

theorem split (gs : List Gate) :
    (active gs).length + (outsiders gs).length = (absent true gs).length :=
  Five.splitLength _ _

theorem oddIn (m : x ∈ wires gs) (o : oddMask x = true) (n : x ∉ core true) :
    x ∈ helpers true gs := by
  have i : x ∈ gs.map val := (List.mem_append.mp m).resolve_right
    (fun k => n (List.mem_append.mpr (.inl k)))
  simp [helpers,oddResults,i,o,n]

theorem oddCase (m : x ∈ wires gs) (o : oddMask x = true) :
    Near x 3 ∨ x ∈ shadow gs := by
  by_cases a : x ∈ core true
  · exact .inl ((atom a).le (by decide))
  by_cases z : rCount true gs x = 0
  · exact .inr (List.mem_filter.mpr ⟨oddIn m o a,decide_eq_true z⟩)
  exact .inl (oddThree (gs:=gs) (by omega))

theorem evenCase (m : x ∈ wires gs) (o : oddMask x = false) :
    Near x 4 ∨ x ∈ outsiders gs := by
  by_cases a : x ∈ listed true gs
  · exact .inl ((pair a).le (by decide))
  have i : x ∈ absent true gs := List.mem_filter.mpr ⟨evenMem true m o,by simp [a]⟩
  by_cases p : neighbors true gs x = []
  · exact .inr (List.mem_filter.mpr ⟨i,by simp [p]⟩)
  exact .inl (four (gs:=gs) (List.mem_filter.mpr ⟨i,decide_eq_true p⟩))

def debt (x z : Mask) := shade x ^^^ (shade (x ^^^ z) ^^^ shade z)
def cross (gs : List Gate) (D : Word) := (shadow gs).flatMap fun x => D.map (debt x)

theorem crossLen (gs : List Gate) (D : Word) :
    (cross gs D).length = (shadow gs).length * D.length := by
  unfold cross
  induction shadow gs with
  | nil => simp
  | cons h T ih => simp [ih,Nat.add_mul,Nat.add_comm]

/-- Every mixed equation outside the short region can be charged to a pair
consisting of a helper and an even label. Each pair gives just one vector. -/
theorem mixed {g : Gate} (wf : wellFormed gs) (i : g ∈ gs)
    (cover : ∀ e ∈ wires gs, oddMask e = false → Near e 4 ∨ e ∈ D)
    (m : Mixed true g x z) : chargeOf g = 0 ∨ chargeOf g ∈ cross gs D := by
  obtain ⟨nb,ox,oz,y,my,p⟩ := m
  have u := allWires wf i
  have e := eqn_xor p
  rcases cover z (u (p.mem_iff.mpr (by simp))) oz with f|d
  · have s : Near x 5 := e.symm ▸ (atom my).add f
    exact .inl (quiet p s (atom my) f (by decide) (by decide) (by decide) (by decide))
  rcases oddCase (u (p.mem_iff.mpr (by simp : x ∈ [x,y,z]))) ox with a|b
  · have t : z = y ^^^ x := by bv_decide
    have s : Near z 4 := t.symm ▸ (atom my).add a
    exact .inl (quiet p a (atom my) s (by decide) (by decide) (by decide) (by decide))
  right
  have h : chargeOf g = debt x z := by
    rw [chargeOf,xx_perm (p.map shade),debt,show x ^^^ z = y by bv_decide]
    simp [xx]
  exact List.mem_flatMap.mpr ⟨x,b,List.mem_map.mpr ⟨z,d,h.symm⟩⟩

theorem cut (ok : Run true gs)
    (cover : ∀ e ∈ wires gs, oddMask e = false → Near e 4 ∨ e ∈ D) :
    3 ≤ Y gs + HH true gs + ((shadow gs).length : Int) * D.length := by
  let K := (Dense.paidGates true gs).map chargeOf
  have k : 3 ≤ (K ++ cross gs D).length := by
    apply rank ok
    intro g mg
    by_cases a : 1 ≤ Dense.tax true g
    · exact memberSum (List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨g,List.mem_filter.mpr ⟨mg,decide_eq_true a⟩,rfl⟩)))
    by_cases u : bb true g = true
    · obtain ⟨x,mx,y,my,z,mz,p⟩ := Dense.boundaryEq mg u
      rw [quiet p (atom mx) (atom my) (pair mz) (by decide) (by decide) (by decide) (by decide)]
      exact zero _
    obtain ⟨_,_,p⟩ := (mixed_or_paid true g).resolve_left (by
      simp [counted,u];unfold Dense.tax at a;omega)
    rcases mixed ok.1 mg cover p with e|m
    · rw [e];exact zero _
    exact memberSum (List.mem_append.mpr (.inr m))
  rw [List.length_append,crossLen,show K.length = (Dense.paidGates true gs).length from List.length_map _] at k
  have := Dense.paidCost true gs
  rw [← Int.natCast_mul]
  omega

theorem contactCut (ok : Run true gs) :
    3 ≤ Y gs + HH true gs + ((shadow gs).length : Int) * (outsiders gs).length :=
  cut ok fun _ m o => evenCase m o

end
#print axioms MC.Ten.contactCut
end MC.Ten
