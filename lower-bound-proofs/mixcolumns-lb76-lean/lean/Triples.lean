import Dependency

/-! Construction of buckets of boundary triples from the rows themselves.
The only native evaluation is the closed finite calculation at the end. -/
namespace MC.Sharing

def col (i : Nat) : Mask :=
  (List.range 32).foldl (fun w j =>
    if (row j).getLsbD i then w ||| unit j else w) 0

def core (transpose : Bool) :=
  inputs ++ (if transpose then (List.range 32).map col else outputs)

def pairs (B : Word) := B.flatMap fun a => B.map fun b => a ^^^ b

theorem in_pairs {B : Word} {a b : Mask} (ha : a ∈ B) (hb : b ∈ B) : a ^^^ b ∈ pairs B :=
  List.mem_flatMap.mpr ⟨a,ha,List.mem_map.mpr ⟨b,hb,rfl⟩⟩

abbrev Bucket := Mask × List Word
abbrev Table := Std.HashMap Mask (List Word)

def triples (B : Word) : List (Mask × Word) :=
  B.flatMap fun a => B.flatMap fun b =>
    if a < b then (B.filter (fun c => b < c)).map fun c => (a ^^^ b ^^^ c, [a,b,c])
    else []

def put (m : Table) (p : Mask × Word) : Table :=
  m.insert p.1 (p.2 :: m[p.1]?.getD [])

def table (B : Word) := (triples B).foldl put (∅ : Table)

private theorem keep (m : Table) (p : Mask × Word) (h : Mask) (t : Word) :
    t ∈ ((put m p)[h]?).getD [] ↔ (h,t) = p ∨ t ∈ (m[h]?).getD [] := by
  rcases p with ⟨k,u⟩
  by_cases e : k = h
  · subst k
    simp [put]
  · simp [put,Std.HashMap.getElem?_insert,e,Ne.symm e]

private theorem fold_spec (xs : List (Mask × Word)) (m : Table) (h : Mask) (t : Word) :
    t ∈ ((xs.foldl put m)[h]?).getD [] ↔ (h,t) ∈ xs ∨ t ∈ (m[h]?).getD [] := by
  induction xs generalizing m with
  | nil => simp
  | cons p ps ih =>
    rw [List.foldl_cons,ih,keep,List.mem_cons]
    simp only [or_assoc]; exact or_left_comm

theorem table_spec {B : Word} {h : Mask} {t : Word} :
    t ∈ ((table B)[h]?).getD [] ↔
    ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B, a < b ∧ b < c ∧ h = a ^^^ b ^^^ c ∧ t = [a,b,c] := by
  rw [table,fold_spec]
  simp only [Std.HashMap.getElem?_empty,Option.getD_none,List.not_mem_nil,or_false,
    triples,List.mem_flatMap]
  constructor
  · rintro ⟨a,ha,b,hb,hm⟩
    split at hm
    · rename_i ab
      obtain ⟨c,hc,eq⟩ := List.mem_map.mp hm
      obtain ⟨bc,ht⟩ := Prod.mk.inj eq
      exact ⟨a,ha,b,hb,c,(List.mem_filter.mp hc).1,ab,
        of_decide_eq_true (List.mem_filter.mp hc).2,bc.symm,ht.symm⟩
    · contradiction
  · rintro ⟨a,ha,b,hb,c,hc,ab,bc,rfl,rfl⟩
    refine ⟨a,ha,b,hb,?_⟩
    rw [if_pos ab]
    exact List.mem_map.mpr ⟨c,List.mem_filter.mpr ⟨hc,decide_eq_true bc⟩,rfl⟩

def fullRows (B : Word) : List Bucket :=
  (table B).toList.filter fun p => p.2.length == 3

def overlaps (xs ys : List Word) : Bool :=
  xs.any fun a => xs.any fun b =>
    (a.all fun x => !b.contains x) && ys.any fun c => ys.any fun d =>
    decide ((a ++ b).Perm (c ++ d))

def geometry (B : Word) : Bool :=
  let ts := (table B).toList
  let full := fullRows B
  let e := pairs B
  (ts.all fun p => decide (p.2.length ≤ 3)) &&
  (full.all fun p =>
    !(e.contains p.1) && !(B.contains p.1) &&
    (full.all fun q => p.1 == q.1 || !(e.contains (p.1 ^^^ q.1)) || overlaps p.2 q.2))

set_option maxRecDepth 6000
set_option maxHeartbeats 2000000

theorem checked (transpose : Bool) : geometry (core transpose) = true := by
  cases transpose <;> native_decide

theorem multiplicity (transpose : Bool) (h : Mask) :
    (((table (core transpose))[h]?).getD []).length ≤ 3 := by
  have ht := (Bool.and_eq_true _ _).mp (checked transpose) |>.1
  cases e : (table (core transpose))[h]? with
  | none => decide
  | some xs =>
    exact of_decide_eq_true (List.all_eq_true.mp ht (h,xs)
      (Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr e))

end MC.Sharing
