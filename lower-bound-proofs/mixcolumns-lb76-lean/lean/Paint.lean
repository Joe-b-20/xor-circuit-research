import CircuitSlots
namespace MC.Paint
open MC.Short
set_option maxHeartbeats 3000000

/-- Number of gates whose two operands have odd parity. -/
def oo (g : Gate) : Bool := oddMask g.1 && oddMask g.2
def joins (gs : List Gate) := (gs.filter oo).length

def palette : List Nat → List Nat
  | [] => []
  | x::xs => if x ∈ xs then palette xs else x :: palette xs
def card (L : List Nat) := (palette L).length

theorem mem {x : Nat} {L : List Nat} : x ∈ palette L ↔ x ∈ L := by
  induction L with
  | nil => simp [palette]
  | cons y ys ih =>
    rw [palette]; split
    · rename_i m
      rw [ih,List.mem_cons]
      exact ⟨Or.inr,fun h => h.elim (fun e => e.symm ▸ m) id⟩
    · simp [ih]

theorem nd (L : List Nat) : (palette L).Nodup := by
  induction L with
  | nil => exact List.nodup_nil
  | cons y ys ih =>
    rw [palette]; split
    · exact ih
    · exact List.nodup_cons.mpr ⟨fun h => by simp_all [mem],ih⟩

private theorem length_le {xs ys : List Nat} (d : xs.Nodup)
    (sub : xs ⊆ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp d
    have hx := sub List.mem_cons_self
    have he := ih nd (ys := ys.erase x) (by
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hy)))
    rw [List.length_erase_of_mem hx] at he
    have pos := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

theorem mono {L R : List Nat} (s : L ⊆ R) : card L ≤ card R :=
  length_le (nd L) (fun _ h => mem.mpr (s (mem.mp h)))

def collapse (x y a : Nat) := if a = x then y else a
theorem lose (L : List Nat) (x y : Nat) :
    card L ≤ card (L.map (collapse x y)) + 1 := by
  apply length_le (ys := x :: palette (L.map (collapse x y))) (nd L)
  intro a ha
  by_cases e : a = x
  · exact List.mem_cons.mpr (Or.inl e)
  exact List.mem_cons.mpr (.inr (mem.mpr (List.mem_map.mpr ⟨a,mem.mp ha,if_neg e⟩)))

def linear (A : Mask → Nat) := ∀ x y, A (x ^^^ y) = A x ^^^ A y
theorem xorLC (x y z : Nat) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
  rw [← Nat.xor_assoc,Nat.xor_comm x y,Nat.xor_assoc]
theorem xorCancel (x y : Nat) : x ^^^ (x ^^^ y) = y := by rw [← Nat.xor_assoc,Nat.xor_self,Nat.zero_xor]
theorem addBit (x y : Bool) (a b c : Nat) :
    (if x ^^ y then a else 0) ^^^ (b ^^^ c) =
    ((if x then a else 0) ^^^ b) ^^^ ((if y then a else 0) ^^^ c) := by
  cases x <;> cases y <;> simp only [Bool.false_xor,Bool.true_xor,Bool.not_false,
    Bool.not_true, Bool.false_eq_true, if_true, if_false, Nat.zero_xor]
  · rw [xorLC b]
  · rw [Nat.xor_assoc]
  · rw [Nat.xor_assoc,xorLC b,xorCancel]
def images (f : Nat → Nat) (is : List Nat) (x : Mask) :=
  is.foldr (fun i r => (if x.getLsbD i then f i else 0) ^^^ r) 0
theorem images_lin (f : Nat → Nat) (is : List Nat) : linear (images f is) := by
  intro x y
  induction is with
  | nil => simp [images]
  | cons i is ih =>
    unfold images at *
    simp only [List.foldr_cons,ih]
    rw [BitVec.getLsbD_xor]
    exact addBit _ _ _ _ _

def pos (x : Mask) := ((List.range 32).filter x.getLsbD).headD 0

theorem initList : inputs.map pos = List.range 32 := by native_decide
theorem asSingle (f : Nat → Nat) (x : Mask) (is : List Nat) (j : Nat)
    (one : is.filter x.getLsbD = [j]) : images f is x = f j := by
  have g (js : List Nat) : images f js x =
      (js.filter x.getLsbD).foldr (fun i r => f i ^^^ r) 0 := by
    induction js with
    | nil => rfl
    | cons a as ih =>
      unfold images at *
      cases e : x.getLsbD a <;> simp [e,ih]
  rw [g,one]; simp
theorem initial (f : Nat → Nat) (x : Mask) (m : x ∈ inputs) :
    images f (List.range 32) x = f (pos x) := by
  have h : inputs.all (fun y => ((List.range 32).filter y.getLsbD) == [pos y]) = true := by
    native_decide
  exact asSingle f x _ _ (beq_iff_eq.mp (List.all_eq_true.mp h x m))

def Paints (gs : List Gate) (c : Mask → Nat) :=
  ∀ f : Nat → Nat, ∃ A, linear A ∧
    ∀ x ∈ wires gs, A x = if oddMask x then f (c x) else 0

/-- Merging two input colors on an odd-odd gate loses at most one
class. Any assignment to the surviving colors extends linearly. -/
theorem coloring {gs : List Gate} (hw : wellFormed gs = true) :
    ∃ c, Paints gs c ∧ 32 ≤ card (inputs.map c) + joins gs := by
  induction gs with
  | nil =>
    refine ⟨pos,?_,?_⟩
    · intro f
      refine ⟨_,images_lin f (List.range 32),?_⟩
      intro x hx
      have m : x ∈ inputs := hx
      rw [boundary_odd false x (by simp [Sharing.core,m])]
      exact initial f x m
    · rw [initList]; native_decide
  | cons g gs ih =>
    obtain ⟨⟨ha,hb⟩,h⟩ := wf_cons.mp hw
    obtain ⟨c,old,cost⟩ := ih h
    by_cases dup : val g ∈ wires gs
    · refine ⟨c,?_,?_⟩
      · intro f
        obtain ⟨A,l,p⟩ := old f
        exact ⟨A,l,fun x hx => p x ((List.mem_cons.mp hx).elim (fun e => e.symm ▸ dup) id)⟩
      · unfold joins at *
        rw [List.filter_cons]; split <;> simp_all only [List.length_cons] <;> omega
    let b := if oo g then collapse (c g.1) (c g.2) else id
    let k := if oddMask g.1 then c g.1 else c g.2
    let C := fun x => b (if x = val g then k else c x)
    have prior (x) (m : x ∈ wires gs) : C x = b (c x) := by
      simp only [C, if_neg (show x ≠ val g from fun e => dup (e ▸ m))]
    refine ⟨C,?_,?_⟩
    · intro f
      obtain ⟨A,l,p⟩ := old (f ∘ b)
      refine ⟨A,l,?_⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl|m
      · have new : C (val g) = b k := by simp [C]
        rw [new,val,l,p g.1 ha,p g.2 hb,odd_additive _ _]
        cases a : oddMask g.1 <;> cases v : oddMask g.2 <;>
          simp [b,k,oo,a,v,collapse]
      · rw [prior x m]; exact p x m
    · have E : inputs.map C = (inputs.map c).map b := by
        rw [List.map_map]
        exact List.map_congr_left fun x m => prior x (List.mem_append.mpr (.inr m))
      rw [E]
      unfold joins at *
      by_cases a : oo g = true
      · have := lose (inputs.map c) (c g.1) (c g.2)
        simp only [b,a,if_true,List.filter_cons,List.length_cons]
        omega
      · simpa [List.filter_cons,a,b] using cost

#print axioms MC.Paint.coloring
end MC.Paint
