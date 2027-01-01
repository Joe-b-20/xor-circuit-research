import Innovations
namespace MC.Mark
open MC.Short MC.Sharing MC.Innovations
set_option maxRecDepth 9000
set_option maxHeartbeats 4000000

def limit (t : Bool) := if t then 2 else 4
def places (t : Bool) := (Std.HashSet.ofList (pairs (core t))).toList
abbrev Dict := Std.HashMap Mask Word

def make (L : List (Mask × Mask)) : Dict :=
  L.foldl (fun m a => L.foldl (fun m b =>
    if a.1 ≤ b.1 then
      let x := a.1 ^^^ b.1
      let z := a.2 ^^^ b.2
      let old := m[x]?.getD []
      if old.contains z then m else m.insert x (z::old)
    else m) m) (∅ : Dict)

def tagged (t : Bool) :=
  let M := Innovations.table t
  (places t).map fun x => (x, M[x]?.getD 0)
def bucket (m : Dict) (t : Bool) (v : Mask) := (m[v]?.getD []).take (limit t)

def test (t : Bool) (L : List (Mask × Mask)) :=
  let m := make L
  L.all fun a => L.all fun b =>
    (bucket m t (a.1 ^^^ b.1)).contains (a.2 ^^^ b.2)

def good (t : Bool) := test t (tagged t)

theorem forward : good false = true := by native_decide
theorem backward : good true = true := by native_decide

def unary (t : Bool) := bucket (make (tagged t)) t
theorem cap (t : Bool) (v : Mask) : (unary t v).length ≤ limit t :=
  List.length_take_le ..

theorem listed (t : Bool) {x : Mask} (m : x ∈ pairs (core t)) : (x,lab t x) ∈ tagged t := by
  have h : x ∈ places t := by simpa [places,Std.HashSet.mem_toList,Std.HashSet.mem_ofList] using m
  exact List.mem_map.mpr ⟨x,h,rfl⟩

theorem look (t : Bool) (L : List (Mask × Mask)) (p : test t L)
    {x y i j : Mask} (a : (x,i) ∈ L) (b : (y,j) ∈ L) :
    i ^^^ j ∈ bucket (make L) t (x ^^^ y) := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp p _ a) _ b
  rw [List.contains_iff_mem] at h
  exact h

theorem locate (t : Bool) {x y : Mask} (a : x ∈ pairs (core t)) (b : y ∈ pairs (core t)) :
    lab t x ^^^ lab t y ∈ unary t (x ^^^ y) := by
  have p : good t := by cases t;exact forward;exact backward
  exact look t (tagged t) p (listed t a) (listed t b)

#print axioms MC.Mark.locate
end MC.Mark
