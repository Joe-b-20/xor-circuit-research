import Std

/-! Combinatorial bounds on possible pairs of mixed parents. Repeated
elements in the input are allowed. Distinct values of the key partition
the list into nonempty classes. -/

namespace MC.Bipolar
set_option maxHeartbeats 1500000
variable {α β : Type} [DecidableEq β]

def distinctKeys (key : α → β) : List α → List β
| [] => []
| x::xs =>
  let ks := distinctKeys key xs
  if key x ∈ ks then ks else key x :: ks

theorem spec (key : α → β) (L : List α) (b : β) :
    b ∈ distinctKeys key L ↔ ∃ x ∈ L, key x = b := by
  induction L with
  | nil => simp [distinctKeys]
  | cons x L ih =>
    rw [distinctKeys]
    split <;> simp only [List.mem_cons] <;> grind

theorem mem (key : α → β) {L : List α} {x : α} (m : x ∈ L) :
    key x ∈ distinctKeys key L := (spec key L _).mpr ⟨x,m,rfl⟩

theorem nodup (key : α → β) (L : List α) : (distinctKeys key L).Nodup := by
  induction L with
  | nil => simp [distinctKeys]
  | cons x L ih =>
    rw [distinctKeys]
    split
    · exact ih
    · exact List.nodup_cons.mpr ⟨by assumption,ih⟩

theorem length (key : α → β) (L : List α) : (distinctKeys key L).length ≤ L.length := by
  induction L with
  | nil => simp [distinctKeys]
  | cons x L ih =>
    rw [distinctKeys,List.length_cons]
    split
    · omega
    · rw [List.length_cons];omega

private def bucket (key : α → β) (L : List α) (b : β) := L.filter fun x => decide (key x = b)
private def mass (key : α → β) (L : List α) : List β → Nat
| [] => 0
| b::bs => (bucket key L b).length + mass key L bs

private theorem addOne (key : α → β) (x : α) (L : List α) (K : List β) (d : K.Nodup) :
    mass key (x::L) K = mass key L K + if key x ∈ K then 1 else 0 := by
  induction K with
  | nil => simp [mass]
  | cons b K ih =>
    obtain ⟨n,t⟩ := List.nodup_cons.mp d
    rw [mass,mass,ih t]
    by_cases q : key x = b
    · simp [bucket,q,n,Nat.add_comm,Nat.add_left_comm]
    · simp [bucket,q,Nat.add_assoc]

private theorem total (key : α → β) (L : List α) (K : List β) (d : K.Nodup)
    (s : ∀ x ∈ L, key x ∈ K) : mass key L K = L.length := by
  induction L with
  | nil =>
    clear s d
    induction K with
    | nil => rfl
    | cons b K ih => simp [mass,bucket,ih]
  | cons x L ih =>
    rw [List.length_cons,addOne key x L K d,if_pos (s _ List.mem_cons_self)]
    rw [ih (fun y m => s _ (List.mem_cons_of_mem _ m))]

private theorem full (key : α → β) (L : List α) :
    mass key L (distinctKeys key L) = L.length :=
  total key L _ (nodup key L) (fun _ m => mem key m)

private theorem room (key : α → β) (L : List α) {K : List β} (s : K ⊆ distinctKeys key L) :
    K.length ≤ mass key L K := by
  induction K with
  | nil => simp
  | cons b K ih =>
    obtain ⟨m,h⟩ := List.cons_subset.mp s
    obtain ⟨x,k,rfl⟩ := (spec key L _).mp m
    have : 0 < (bucket key L (key x)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨k,decide_eq_true rfl⟩)
    have := ih h
    rw [mass,List.length_cons]
    omega

private def block (color : α → Bool) (L : List α) :=
  (L.filter fun v => !color v).flatMap fun x => (L.filter color).map fun y => (x,y)

def pairs (color : α → Bool) (key : α → β) (L : List α) :=
  (distinctKeys key L).flatMap fun b => block color (bucket key L b)

theorem cover (color : α → Bool) (key : α → β) {L : List α} {x y : α}
    (m : x ∈ L) (n : y ∈ L) (e : key x = key y) (d : color x ≠ color y) :
    (x,y) ∈ pairs color key L ∨ (y,x) ∈ pairs color key L := by
  have a : x ∈ bucket key L (key x) := List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩
  have b : y ∈ bucket key L (key x) := List.mem_filter.mpr ⟨n,decide_eq_true e.symm⟩
  by_cases q : color x = false
  · have r : color y = true := by cases f : color y <;> simp_all
    exact .inl (List.mem_flatMap.mpr ⟨_,mem key m,List.mem_flatMap.mpr
      ⟨x,List.mem_filter.mpr ⟨a,by simp [q]⟩,List.mem_map.mpr ⟨y,List.mem_filter.mpr ⟨b,r⟩,rfl⟩⟩⟩)
  have r : color x = true := by simpa using q
  have t : color y = false := by cases f : color y <;> simp_all
  exact .inr (List.mem_flatMap.mpr ⟨_,mem key m,List.mem_flatMap.mpr
    ⟨y,List.mem_filter.mpr ⟨b,by simp [t]⟩,List.mem_map.mpr ⟨x,List.mem_filter.mpr ⟨a,r⟩,rfl⟩⟩⟩)

private def triangle : List α → List (α × α)
| [] => []
| a::L => (L.map fun b => (a,b)) ++ triangle L

def allPairs (key : α → β) (L : List α) :=
  (distinctKeys key L).flatMap fun b => triangle (bucket key L b)

private theorem triangleIn {L : List α} {x y : α} (a : x ∈ L) (b : y ∈ L) (d : x ≠ y) :
    (x,y) ∈ triangle L ∨ (y,x) ∈ triangle L := by
  induction L with
  | nil => contradiction
  | cons u L ih =>
    rw [triangle]
    rcases List.mem_cons.mp a with rfl|m
    · exact .inl (List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨y,(List.mem_cons.mp b).resolve_left (Ne.symm d),rfl⟩)))
    rcases List.mem_cons.mp b with rfl|n
    · exact .inr (List.mem_append.mpr (.inl (List.mem_map.mpr ⟨x,m,rfl⟩)))
    exact (ih m n).imp (fun h => List.mem_append.mpr (.inr h)) (fun h => List.mem_append.mpr (.inr h))

theorem allCover (key : α → β) {L : List α} {x y : α}
    (m : x ∈ L) (n : y ∈ L) (e : key x = key y) (d : x ≠ y) :
    (x,y) ∈ allPairs key L ∨ (y,x) ∈ allPairs key L := by
  have a : x ∈ bucket key L (key x) := List.mem_filter.mpr ⟨m,decide_eq_true rfl⟩
  have b : y ∈ bucket key L (key x) := List.mem_filter.mpr ⟨n,decide_eq_true e.symm⟩
  exact (triangleIn a b d).imp (fun h => List.mem_flatMap.mpr ⟨_,mem key m,h⟩)
    (fun h => List.mem_flatMap.mpr ⟨_,mem key m,h⟩)

private theorem blockLength (color : α → Bool) (L : List α) :
    (block color L).length = (L.filter fun x => !color x).length * (L.filter color).length := by
  unfold block
  generalize (L.filter fun x => !color x) = A
  induction A with
  | nil => simp
  | cons a A ih =>
    rw [List.flatMap_cons,List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]

private theorem sqSum (a b : Nat) : 4 * (a*b) ≤ (a+b)^2 := by
  have sub (x y : Nat) : 4 * ((x+y)*x) ≤ (x+y+x)^2 := by
    simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_comm y x]
    omega
  rcases Nat.le_total a b with h|h
  · obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.mul_comm a,Nat.add_comm a (a+k)]
    exact sub _ _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  exact sub _ _

private theorem blockBound (color : α → Bool) (L : List α) :
    4 * (block color L).length ≤ L.length ^ 2 := by
  have t : (L.filter fun x => !color x).length + (L.filter color).length = L.length := by
    induction L with
    | nil => simp
    | cons a L ih =>
      cases h : color a <;> simp [h] <;> omega
  rw [blockLength]
  have z := sqSum (L.filter fun x => !color x).length (L.filter color).length
  rw [t] at z
  exact z

private theorem triangleBound (L : List α) :
    2 * (triangle L).length = L.length * (L.length - 1) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [triangle,List.length_append,List.length_map,List.length_cons,Nat.add_sub_cancel,
      Nat.mul_add,ih,Nat.succ_mul L.length L.length,Nat.mul_sub,Nat.mul_one]
    have w : L.length ≤ L.length * L.length := by
      cases m : L.length with
      | zero => simp
      | succ n => rw [Nat.succ_mul];omega
    omega

private theorem combine (u v x y : Nat) (a : 4*u ≤ (x+1)^2) (b : 4*v ≤ (y+1)^2) :
    4*(u+v) ≤ (x+y+1)^2 := by
  by_cases p : x = 0
  · rw [p, Nat.zero_add]
    rw [p] at a
    simp at a
    omega
  by_cases q : y = 0
  · rw [q, Nat.add_zero]
    rw [q] at b
    simp at b
    omega
  have z : 1 ≤ x*y := Nat.mul_le_mul (show 1 ≤ x by omega) (show 1 ≤ y by omega)
  simp only [Nat.pow_two,Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul,Nat.mul_comm y x] at *
  omega

private theorem squareBound (color : α → Bool) (key : α → β) (L : List α)
    (K : List β) (s : K ⊆ distinctKeys key L) :
    4 * (K.flatMap fun b => block color (bucket key L b)).length ≤
      (mass key L K - K.length + 1)^2 := by
  induction K with
  | nil => simp
  | cons b K ih =>
    obtain ⟨m,h⟩ := List.cons_subset.mp s
    obtain ⟨x,k,rfl⟩ := (spec key L _).mp m
    have o : 0 < (bucket key L (key x)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨k,decide_eq_true rfl⟩)
    have := room key L h
    have g := blockBound color (bucket key L (key x))
    have r := combine _ _ ((bucket key L (key x)).length - 1) _
      (by rw [Nat.sub_add_cancel o];exact g) (ih h)
    rw [List.flatMap_cons,List.length_append,mass,List.length_cons]
    rw [show (bucket key L (key x)).length + mass key L K - (K.length + 1) =
      (bucket key L (key x)).length - 1 + (mass key L K - K.length) by omega]
    exact r

theorem bound (color : α → Bool) (key : α → β) (L : List α) :
    4 * (pairs color key L).length ≤ (L.length - (distinctKeys key L).length + 1)^2 := by
  have a := squareBound color key L _ (List.Subset.refl _)
  rw [full] at a
  exact a

private theorem allAux (key : α → β) (L : List α) (K : List β) (s : K ⊆ distinctKeys key L) :
    2 * (K.flatMap fun b => triangle (bucket key L b)).length ≤
      (mass key L K - K.length + 1) * (mass key L K - K.length) := by
  induction K with
  | nil => simp
  | cons b K ih =>
    obtain ⟨m,h⟩ := List.cons_subset.mp s
    obtain ⟨x,k,rfl⟩ := (spec key L _).mp m
    have o : 0 < (bucket key L (key x)).length :=
      List.length_pos_of_mem (List.mem_filter.mpr ⟨k,decide_eq_true rfl⟩)
    have := room key L h
    rw [List.flatMap_cons,List.length_append,mass,List.length_cons,Nat.mul_add,triangleBound]
    rw [show (bucket key L (key x)).length + mass key L K - (K.length + 1) =
      (bucket key L (key x)).length - 1 + (mass key L K - K.length) by omega]
    have aux (u v a : Nat) (t : a ≤ (v+1)*v) : (u+1)*u + a ≤ (u+v+1)*(u+v) := by
      simp only [Nat.succ_mul,Nat.add_mul,Nat.mul_add] at *
      omega
    have r := aux ((bucket key L (key x)).length - 1) _ _ (ih h)
    rw [Nat.sub_add_cancel o] at r
    exact r

theorem allBound (key : α → β) (L : List α) :
    2 * (allPairs key L).length ≤
      (L.length - (distinctKeys key L).length + 1) * (L.length - (distinctKeys key L).length) := by
  have a := allAux key L _ (List.Subset.refl _)
  rw [full] at a
  exact a
end MC.Bipolar
