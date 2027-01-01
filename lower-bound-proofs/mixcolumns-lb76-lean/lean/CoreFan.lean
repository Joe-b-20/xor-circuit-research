import CoreNumbers
namespace MC.Island
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense MC.Bridge
set_option maxHeartbeats 4500000
noncomputable section
open Classical
variable {gs : List Gate} {h x y z v w : Mask} {A B : Word}

def Separated (gs : List Gate) (A : Word) := A.Nodup ∧ A ⊆ absent true gs ∧
  ∀ x ∈ A, ∀ y ∈ A, x ≠ y → ¬ Five.Link true gs x y

theorem countSep (fr : Fresh gs) (p : Separated gs A) :
    A.length * (A.length-1) ≤ (gaps gs).length := by
  rw [← orderSize]
  apply subLen (orderND p.1 p.1)
  intro r m
  obtain ⟨a,b,c⟩ := (orderMem p.1).mp m
  exact (holeMem (aND fr)).mpr ⟨p.2.1 a,p.2.1 b,c.symm,p.2.2 _ a _ b c.symm⟩

theorem merge (a : Separated gs A) (b : Separated gs B)
    (k : ∀ x ∈ A, ∀ y ∈ B, ¬ (x = y ∨ Five.Link true gs x y)) :
    Separated gs (A ++ B) := by
  refine ⟨List.nodup_append.mpr ⟨a.1,b.1,fun _ i _ j e => k _ i _ j (.inl e)⟩,
    List.append_subset.mpr ⟨a.2.1,b.2.1⟩,?_⟩
  intro x i y j e
  rcases List.mem_append.mp i with i|i <;> rcases List.mem_append.mp j with j|j
  · exact a.2.2 _ i _ j e
  · exact fun l => k _ i _ j (.inr l)
  · exact fun l => k _ j _ i (.inr l.sym)
  exact b.2.2 _ i _ j e

/-- Compare the two requests on a fixed signal h along a short difference. -/
theorem compareDebt {n m : Nat}
    (u : Near (h ^^^ x) n) (r : Near (h ^^^ y) n)
    (t : Near (x ^^^ y) m) (p : n ≤ 4) (q : m ≤ 4) (l : n+n+m < 12)
    (k : shade x ^^^ shade y = shade (x ^^^ y)) : debt h x = debt h y := by
  have d := smallLaw u r t (by omega) (by omega) (by omega) l (by bv_decide)
  unfold debt
  rw [← k] at d
  bv_decide

def Arm (h v x : Mask) := Near x 4 ∧ Near (h ^^^ x) 4 ∧ debt h x = v

theorem crossArm (a : Arm h v x) (b : Arm h w y) (n : v ≠ w) :
    ¬ (x = y ∨ Five.Link true gs x y) := by
  intro contact
  have t := linked contact
  apply n
  rw [← a.2.2,← b.2.2]
  exact compareDebt a.2.1 b.2.1 t (by decide) (by decide) (by decide)
    (smallLaw a.1 b.1 t (by decide) (by decide) (by decide) (by decide) rfl)

structure Blade (gs : List Gate) (h v : Mask) (A : Word) : Prop where
  sep : Separated gs A
  size : A.length = 2
  arm : ∀ x ∈ A, Arm h v x

theorem fan {u : Mask} {C : Word} (fr : Fresh gs) (a : Blade gs h v A)
    (b : Blade gs h w B) (c : Blade gs h u C) (s : v ≠ w) (t : v ≠ u) (r : w ≠ u) :
    30 ≤ (gaps gs).length := by
  have ab := merge a.sep b.sep (fun x i y j => crossArm (a.arm _ i) (b.arm _ j) s)
  have p := merge ab c.sep (by
    intro x i y j
    rcases List.mem_append.mp i with k|k
    · exact crossArm (a.arm _ k) (c.arm _ j) t
    exact crossArm (b.arm _ k) (c.arm _ j) r)
  have l := countSep fr p
  rw [List.length_append,List.length_append,a.size,b.size,c.size] at l
  exact l

theorem blade {g : Gate} (p : (eqn g).Perm [h,x,y])
    (a : Near x 4) (b : Near y 4)
    (i : x ∈ absent true gs) (j : y ∈ absent true gs) (n : chargeOf g ≠ 0) :
    Blade gs h (chargeOf g) [x,y] := by
  have e := eqn_xor p
  have nz : debt x y ≠ 0 := by rw [debt,← e]; rw [chargeForm p] at n;bv_decide
  have o : ¬ (x = y ∨ Five.Link true gs x y) := fun k => noPair a b nz (linked k)
  have d : x ≠ y := fun t => o (.inl t)
  refine ⟨⟨by simp [d],by simp [i,j],?_⟩,rfl,?_⟩
  · intro r m s l t k
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m l
    rcases m with rfl|rfl <;> rcases l with rfl|rfl
    · exact t rfl
    · exact o (.inr k)
    · exact o (.inr k.sym)
    exact t rfl
  intro r m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl
  · have t : h ^^^ r = y := by bv_decide
    exact ⟨a,t.symm ▸ b,by rw [debt,t,chargeForm p];ac_rfl⟩
  have t : h ^^^ r = x := by bv_decide
  exact ⟨b,t.symm ▸ a,by rw [debt,t,chargeForm p]⟩
end
#print axioms MC.Island.fan
end MC.Island
