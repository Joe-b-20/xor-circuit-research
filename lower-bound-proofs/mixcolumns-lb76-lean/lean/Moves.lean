import Exchange
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3500000

theorem oneBill (g : Gate) (p : Bool) : Bill [g] (delta g p) (wt g p) := by
  simpa only [show delta g p ⊻ empty = delta g p by funext x; simp [plus,empty],Int.add_zero] using
    Bill.pay g p Bill.nil

theorem separate (a b r : Mask) (Q : Board) :
    Exchange ((a ^^^ b,r)::Q) ((a,r)::(b,r)::Q) [(a,b)] [] (wt (a,b) (oddMask r)) 0 := by
  constructor
  · have e : left ((a ^^^ b,r)::Q) ⊻ left ((a,r)::(b,r)::Q) = delta (a,b) (oddMask r) := by
      funext x
      change (piece (a ^^^ b) (oddMask r) x ^^ left Q x ^^
        (piece a (oddMask r) x ^^ (piece b (oddMask r) x ^^ left Q x))) =
        (piece (a ^^^ b) (oddMask r) x ^^ piece a (oddMask r) x ^^ piece b (oddMask r) x)
      generalize piece (a ^^^ b) (oddMask r) x = i
      generalize piece a (oddMask r) x = j
      generalize piece b (oddMask r) x = k
      generalize left Q x = l
      cases i <;> cases j <;> cases k <;> cases l <;> decide
    rw [e];exact oneBill _ _
  · have e : right ((a ^^^ b,r)::Q) = right ((a,r)::(b,r)::Q) := by
      funext x
      simp only [right,List.foldr_cons,piece,odd_additive _ _]
      cases r == x <;> simp
    rw [e,same];exact .nil
  · intro i
    simp only [pull,List.foldr_cons,BitVec.getLsbD_xor]
    cases a.getLsbD i <;> cases b.getLsbD i <;> simp [← BitVec.xor_assoc]
  · intro seed wf sub
    exact ⟨wf,by simpa [side,List.cons_subset] using sub,fun _ h => h⟩

theorem merge (v a b : Mask) (Q : Board) :
    Exchange ((v,a)::(v,b)::Q) ((v,a ^^^ b)::Q) [] [(a,b)] 0 (wt (a,b) (oddMask v)) := by
  constructor
  · have e : left ((v,a)::(v,b)::Q) = left ((v,a ^^^ b)::Q) := by
      funext x
      simp only [left,List.foldr_cons,piece,odd_additive _ _]
      cases v == x <;> simp
    rw [e,same];exact .nil
  · have h := (separate a b v (Q.map Prod.swap)).forward
    have sw (A : Board) : left (A.map Prod.swap) = right A := by
      funext x; simp [left,right,List.foldr_map]
    change Bill _ (left (((v,a ^^^ b)::Q).map Prod.swap) ⊻
      left (((v,a)::(v,b)::Q).map Prod.swap)) _ at h
    rw [sw,sw,commute] at h
    exact h
  · intro i
    simp only [pull,List.foldr_cons]
    cases v.getLsbD i <;> simp [BitVec.xor_assoc]
  · intro seed wf sub
    simp only [side,List.map_cons,List.cons_subset] at sub
    refine ⟨wf_cons.mpr ⟨⟨sub.1,sub.2.1⟩,wf⟩,?_,fun _ h => List.mem_cons_of_mem _ h⟩
    exact List.cons_subset.mpr ⟨List.mem_cons_self,fun _ m => List.mem_cons_of_mem _ (sub.2.2 m)⟩

theorem drop (g : Gate) (Q : Board) : Exchange Q Q [g] [] (wt g false) 0 := by
  refine ⟨?_,(triv Q).back,(triv Q).matrix,(triv Q).build⟩
  rw [same,← show delta g false = empty by funext x; simp [delta,plus,piece,empty]]
  exact oneBill _ _

def bundle (v : Mask) (xs : Word) := xs.map (fun a => (v,a))
def bit (a : Mask) : Nat := (oddMask a).toNat
def k (xs : Word) : Nat := (xs.map bit).sum

def gain (v : Mask) (d n : Nat) : Int :=
  12 * ((n : Int)/2) + (if oddMask v then 10 else 4) *
    (max 0 ((d : Int) - ((n : Int)+1)/2 - 1))

theorem gain_single (v x : Mask) : gain v 1 (bit x) = 0 := by
  unfold bit gain
  cases oddMask x <;> cases oddMask v <;> decide

theorem gain_rec (v a b : Mask) (xs : Word)
    (m : xs = [] ∨ oddMask a = oddMask b) :
    gain v (a::b::xs).length (k (a::b::xs)) =
      gain v ((a ^^^ b)::xs).length (k ((a ^^^ b)::xs)) + wt (a,b) (oddMask v) := by
  have kn : k xs ≤ xs.length := by
    clear m;induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      rw [show k (x::xs) = bit x + k xs from rfl,List.length_cons]
      have s : bit x ≤ 1 := by unfold bit;cases oddMask x <;> decide
      omega
  simp only [gain,k,List.length_cons,List.map_cons,List.sum_cons,bit,odd_additive _ _,wt] at *
  rcases m with rfl|e
  · cases oddMask a <;> cases oddMask b <;> cases oddMask v <;> decide
  · rw [e];cases oddMask b <;> cases oddMask v <;>
      simp only [Bool.toNat_true,Bool.toNat_false, Bool.xor_self,if_true,if_false,
        Bool.false_eq_true] <;> omega

end MC.Reverse
