import LocalDegree
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 2600000
noncomputable section
variable {gs : List Gate} {t : Bool}

def loss (q r u : Nat) : Int :=
  10 + 2*isFull r u + 2*plain r u + Five.price q u - 4*(r+u : Nat)

theorem localLoss : ∀ q ∈ [7,8], ∀ r ∈ List.range 4, ∀ u ∈ List.range (q+1),
    0 ≤ loss q r u ∧
    (loss q r u ≤ 4 → r+u ≤ 5 ∧ Five.price q u = pairCost u ∧
      (3 ≤ r+u → loss q r u = if r+u = 5 then 2 else 0)) := by decide +kernel

theorem lossAt (wf : wellFormed gs) (fr : Fresh gs) (q : (absent t gs).length ∈ [7,8])
    {h : Mask} (m : h ∈ helpers t gs) :
    let u := uCount t gs h
    let r := rCount t gs h
    let Q := (absent t gs).length
    0 ≤ loss Q r u ∧
    (loss Q r u ≤ 4 → r+u ≤ 5 ∧ Five.price Q u = pairCost u ∧
      (3 ≤ r+u → loss Q r u = if r+u = 5 then 2 else 0)) := by
  have a : rCount t gs h ≤ 3 := (repLimit wf fr m).1
  have b : uCount t gs h ≤ (absent t gs).length := List.length_filter_le _ _
  exact localLoss _ q _ (List.mem_range.mpr (by omega)) _ (List.mem_range.mpr (by omega))

def penalty (t : Bool) (gs : List Gate) (H : Word) :=
  total t gs H (loss (absent t gs).length)

theorem lossFormula (t : Bool) (gs : List Gate) (H : Word) :
    penalty t gs H = 10*(H.length : Int) + 2*total t gs H isFull + 2*total t gs H plain +
      Five.bill t gs H - 4*(allContacts t gs H).length := by
  induction H with
  | nil => simp [penalty,Five.bill,total,allContacts]
  | cons h H ih =>
    simp only [penalty,Five.bill,total_cons,allContacts,List.flatMap_cons,List.length_append,
      List.length_map,Int.natCast_add,List.length_cons,Int.natCast_one,loss,rCount,uCount] at ih ⊢
    omega

def degree (t : Bool) (gs : List Gate) (h : Mask) := rCount t gs h + uCount t gs h
def five (t : Bool) (gs : List Gate) (H : Word) :=
  H.filter fun h => degree t gs h == 5

theorem smallLoss (ok : Run t gs) (fr : Fresh gs) (use : NoLeaf t gs) (no : HH t gs = 0)
    (q : (absent t gs).length ∈ [7,8]) {H : Word} (sub : H ⊆ helpers t gs)
    (cap : penalty t gs H ≤ 4) :
    (∀ h ∈ H, 3 ≤ degree t gs h ∧ degree t gs h ≤ 5) ∧
    Five.bill t gs H = ((usedPairs t gs H).length : Int) ∧
    penalty t gs H = 2*((five t gs H).length : Int) := by
  have pos (V : Word) (s : V ⊆ helpers t gs) : 0 ≤ penalty t gs V := by
    induction V with
    | nil => exact Int.le_refl _
    | cons v V ih =>
      obtain ⟨m,s⟩ := List.cons_subset.mp s
      unfold penalty;rw [total_cons]
      exact Int.add_nonneg (lossAt ok.1 fr q m).1 (ih s)
  induction H with
  | nil => simp [Five.bill,usedPairs,penalty,total,five]
  | cons h H ih =>
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    have p := pos H s
    obtain ⟨z,d⟩ := lossAt ok.1 fr q m
    have a := contactFloor ok fr use no m
    have eq : penalty t gs (h::H) =
        loss (absent t gs).length (rCount t gs h) (uCount t gs h) + penalty t gs H :=
      total_cons _ _ _ _ _
    rw [eq] at cap
    obtain ⟨b,c,k⟩ := d (by omega)
    specialize k a
    obtain ⟨v,w,x⟩ := ih s (by omega)
    refine ⟨?_,?_,?_⟩
    · intro l i
      rcases List.mem_cons.mp i with rfl|i
      · exact ⟨a,b⟩
      exact v _ i
    · simp only [Five.bill,total_cons,usedPairs,List.flatMap_cons,List.length_append,
        orderSize,Int.natCast_add] at w ⊢
      rw [c,w];rfl
    rw [eq,x,k]
    simp only [five,List.filter_cons,degree,beq_iff_eq]
    split <;> (try simp only [List.length_cons]) <;> omega
end
#print axioms MC.Lane.smallLoss
end MC.Lane
