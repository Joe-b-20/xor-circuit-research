import QuietCompact
namespace MC.QuietGifts
variable {h strong : Bool} {x y d : Val} {A R : List Wire} {p : Wire}
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000

def permit (h : Bool) (K : List Wire) (p : Wire) (x : Val) :=
  ready h x ∨ ∃ r ∈ K, r.2 < p.2 ∧ r.1 = x

theorem realize (u : permit h A p x) (v : permit h A p y) (e : p.1 = x ^^^ y) : can h A p := by
  rcases u with u|⟨r,m,k,s⟩ <;> rcases v with v|⟨t,n,l,w⟩
  · left;rw [e]
    unfold ready at u v;unfold simple
    cases h <;> simp only [Bool.false_eq_true,if_false,if_true] at * <;> bv_decide
  · right;exact ⟨t,n,l,.inl (by rw [w,e,show x ^^^ y ^^^ y = x by bv_decide];exact u)⟩
  · right;exact ⟨r,m,k,.inl (by rw [s,e,show x ^^^ y ^^^ x = y by bv_decide];exact v)⟩
  exact .inr ⟨r,m,k,.inr ⟨t,n,l,by rw [s,w,e]⟩⟩

def clock (L : List Nat) (x : Nat) := BitVec.ofNat 4 (L.filter (· < x)).length

private theorem span (L : List Nat) (x y : Nat) (l : x < y) :
    (L.filter (· < x)).length + (if x ∈ L then 1 else 0) ≤ (L.filter (· < y)).length := by
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.filter_cons,List.filter_cons]
    simp only [List.mem_cons,decide_eq_true_eq]
    split <;> split <;> try simp only [List.length_cons]
    all_goals skip <;> split <;> split at ih <;> first | omega | grind

theorem early (L : List Nat) (l : L.length < 16) {x y : Nat}
    (m : x ∈ L) (t : x < y) : clock L x < clock L y := by
  have a := span L x y t
  rw [if_pos m] at a
  have b := List.length_filter_le (fun i => decide (i < y)) L
  change (clock L x).toNat < (clock L y).toNat
  simp only [clock,BitVec.toNat_ofNat]
  omega
end MC.QuietGifts
