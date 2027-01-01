import Ternary

namespace MC.FourTerm
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def bucket (x : Mask) := ((table B)[x]?).getD []
def full (x : Mask) := (bucket x).length == 3

def checkBase (L : Word) : Bool :=
  let d := table L
  L.all fun a => L.all fun b => L.all fun c =>
    a == b || a == c || b == c ||
    (let x := a ^^^ b ^^^ c
     !L.contains x && (d[x]?.getD []).any fun t => decide ([a,b,c].Perm t))

def checkPairs (L : Word) : Bool :=
  let fs := fullRows L
  let p := Std.HashSet.ofList (pairs L)
  let s := Std.HashSet.ofList L
  fs.all fun x => fs.all fun y =>
    x.1 == y.1 || L.all fun a =>
      let b := x.1 ^^^ y.1 ^^^ a
      !s.contains b || p.contains (x.1 ^^^ a) || p.contains (x.1 ^^^ b)

theorem checkedBase : checkBase B = true := by native_decide
theorem checkedPairs : checkPairs B = true := by native_decide

theorem base3 {a b c : Mask} (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    a ^^^ b ^^^ c ∉ B ∧ ∃ t ∈ bucket (a ^^^ b ^^^ c), [a,b,c].Perm t := by
  have p := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    checkedBase _ ha) _ hb) _ hc
  simpa only [Bool.or_eq_true,beq_iff_eq,ab,ac,bc,false_or,Bool.and_eq_true,
    Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,List.any_eq_true,decide_eq_true_eq,
    bucket] using p

private theorem entry (m : Table) (x : Mask) (h : (m[x]?.getD []).length == 3) :
    (x,m[x]?.getD []) ∈ m.toList := by
  apply Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr
  cases e : m[x]? with
  | none => simp [e] at h
  | some xs => rfl

theorem full_mem (L : Word) (x : Mask) (h : (((table L)[x]?).getD []).length == 3) :
    (x,((table L)[x]?).getD []) ∈ fullRows L :=
  List.mem_filter.mpr ⟨entry (table L) x h,h⟩

theorem collide {x y a b : Mask} (fx : full x = true) (fy : full y = true)
    (ne : x ≠ y) (ha : a ∈ B) (hb : b ∈ B) (eq : x ^^^ y = a ^^^ b) :
    x ^^^ a ∈ pairs B ∨ x ^^^ b ∈ pairs B := by
  have p := List.all_eq_true.mp (List.all_eq_true.mp checkedPairs _ (full_mem B x fx)) _ (full_mem B y fy)
  have e : x ^^^ y ^^^ a = b := by rw [eq,BitVec.xor_comm a b,BitVec.xor_assoc,BitVec.xor_self,BitVec.xor_zero]
  have q := List.all_eq_true.mp ((Bool.or_eq_true _ _).mp p |>.resolve_left
    (fun q => ne (beq_iff_eq.mp q))) a ha
  simp only [e,Bool.or_eq_true,Std.HashSet.contains_iff_mem,
    Std.HashSet.mem_ofList] at q
  simpa [hb] using q

end MC.FourTerm
