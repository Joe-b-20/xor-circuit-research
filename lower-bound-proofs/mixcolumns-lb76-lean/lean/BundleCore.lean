import SupplyObstruction
namespace MC.Cut.Strip.Bundle
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint
set_option maxHeartbeats 6000000
set_option maxRecDepth 13000
noncomputable section
open Classical

/-- A base program supplies its single-position stage. Eight completely
independent straight-line programs supply the outputs. Only the two indicated
pairs get to share additional results. -/
structure Plan where
  root : List Gate
  run : Nat → List Gate

def direct (F : Plan) (i : Nat) := (F.run i).map val ++ stage F.root
def carry (F : Plan) (i : Nat) :=
  if dropHigh i then (direct F (i-1)).filter (fun x => x &&& stripe i == 0) else []
def supply (F : Plan) (i : Nat) := 0 :: (stage F.root ++ carry F i)
def stock (F : Plan) (i : Nat) := (F.run i).map val ++ supply F i
def size (F : Plan) (i : Nat) := (F.run i).length
def totalCost (F : Plan) := kept F.root + (positions.map (size F)).sum

structure Valid (F : Plan) : Prop where
  wf : wellFormed F.root
  fr : Fresh F.root
  ready : ∀ i ∈ positions, containsAll (supply F i) (F.run i)
  out : ∀ i ∈ positions, primary (col i) ⊆ stock F i

variable {F : Plan} {i j : Nat} {x : Mask} {G H : List Gate} {I J : Word}

theorem monoRun (w : containsAll I G) (s : I ⊆ J) : containsAll J G := by
  induction G with
  | nil => trivial
  | cons g G ih =>
    have t : G.map val ++ I ⊆ G.map val ++ J := fun _ m => List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun u => s u))
    exact ⟨t w.1,t w.2.1,ih w.2.2⟩

theorem plain (F : Plan) (a : ¬dropHigh i) : supply F i = 0::stage F.root := by
  simp [supply,carry,a]

theorem permits (F : Plan) (h : dropHigh i) : Permits (stage F.root) (supply F i) i := by
  have z : i = 1 ∨ i = 4 := by simpa [dropHigh] using h
  intro x m
  rcases List.mem_cons.mp m with rfl|m
  · exact .inr (by simp)
  rcases List.mem_append.mp m with m|m
  · exact .inl m
  rw [carry,if_pos h] at m
  have b := beq_iff_eq.mp (List.mem_filter.mp m).2
  rw [(freeAt z).2.1];exact .inr b

theorem prevStock (F : Plan) (h : dropHigh i) (m : x ∈ supply F i) :
    x = 0 ∨ x ∈ direct F (i-1) := by
  rcases List.mem_cons.mp m with rfl|m
  · exact .inl rfl
  right
  rcases List.mem_append.mp m with m|m
  · exact List.mem_append.mpr (.inr m)
  rw [carry,if_pos h] at m
  exact (List.mem_filter.mp m).1

def delta (F : Plan) (j : Nat) := feeAt (stage F.root) j + size F j + 4 - billAt j

theorem atLeast (p : Valid F) (m : i ∈ positions) :
    billAt i ≤ feeAt (stage F.root) i + size F i + 4 := by
  have a : if dropHigh i then Permits (0::stage F.root) (supply F i) i else supply F i = 0::stage F.root := by
    split
    next h => exact fun x u => (permits F h x u).imp_left (fun b => List.mem_cons_of_mem _ b)
    next h => exact plain F h
  have y := segment m (Back.purePlus p.fr) a (p.ready i m) (p.out i m)
  unfold feeAt at *
  rw [Back.bookUnit,Back.bookUnit] at y
  exact y

theorem simpleRun (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) :
    containsAll (0::stage F.root) (F.run i) ∧
    primary (col i) ⊆ (F.run i).map val ++ (0::stage F.root) := by
  rw [← plain F a];exact ⟨p.ready i m,p.out i m⟩

theorem fullRun (p : Valid F) (m : i ∈ positions) (a : ¬dropHigh i) :
    Back.Full (fun j => book j (stage F.root)) i (size F i) := by
  obtain ⟨w,o⟩ := simpleRun p m a
  have d := Back.pack m (Back.purePlus p.fr) w o (Nat.le_refl _)
  simp only [Back.bookUnit] at d;exact d

theorem exactBase {G : List Gate} (fr : Fresh G) (s : i ∈ positions) (n : Joint.margin G i = 0) :
    Joint.fee (stage G) i = cost (book i (stage G)) := by
  have b : bill i (stage G) ≤ Joint.paid G i := by
    clear n
    induction G with
    | nil =>
      have a : ∀ k ∈ positions, bill k (stage []) = 0 := by native_decide
      rw [a _ s];exact Nat.zero_le _
    | cons g G ih =>
      have q := ih fr.2
      rw [stepCount fr s,stage]
      split
      next a =>
        have c := Bool.and_eq_true_iff.mp a
        have v := tick (g:=g) (List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp c.1).2)
          (List.contains_iff_mem.mp c.2) i
        omega
      exact q
  have u : Joint.fee (stage G) i ≤ bill i (stage G) := by
    obtain ⟨_,_,c,_,_,_,d,e,_⟩ := budgets (book i (stage G))
    unfold Joint.fee bill;split <;> split <;> omega
  change _ = bill i (stage G)
  unfold Joint.margin at n
  omega

theorem baseCost (p : Valid F) :
    83 + unused F.root + (positions.map (delta F)).sum ≤ kept F.root + (positions.map (size F)).sum := by
  have sums (s : List Nat) (v : s ⊆ positions) :
      (s.map billAt).sum + (s.map (delta F)).sum = (s.map (feeAt (stage F.root))).sum +
        (s.map (size F)).sum + 4*s.length := by
    induction s with
    | nil => simp
    | cons j s ih =>
      obtain ⟨a,c⟩ := List.cons_subset.mp v
      have l := atLeast p a
      have k := ih c
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [delta];omega
  have w := sums positions (List.Subset.refl _)
  rw [show (positions.map billAt).sum = 115 by native_decide,show positions.length = 8 by decide] at w
  have k : (positions.map (feeAt (stage F.root))).sum ≤ kept F.root :=
    Nat.le_trans (feesAt _) (stageInfo p.fr).2.2.2.2
  change 83 + (kept F.root - (positions.map (feeAt (stage F.root))).sum) + _ ≤ kept F.root + (positions.map (size F)).sum
  omega

def toll (F : Plan) (i : Nat) := Joint.margin F.root i + delta F i
def W (F : Plan) (i : Nat) := book i (stage F.root)
def near (F : Plan) (i : Nat) := W F i ∈ Back.nearSet

theorem sumToll (p : Valid F) : 83 + (positions.map (toll F)).sum ≤ kept F.root + (positions.map (size F)).sum := by
  have fr := p.fr
  have a : (positions.map (feeAt (stage F.root))).sum = (positions.map (Joint.fee (stage F.root))).sum :=
    rotate (fun i => L (if dropHigh i then Kind.first else Kind.diag) (book i (stage F.root)))
      (fun i => L (if freePos i then Kind.start else Kind.step) (book i (stage F.root)))
  have b : ∀ T : List Nat, T ⊆ positions → (T.map (Joint.margin F.root)).sum +
      (T.map (Joint.fee (stage F.root))).sum = (T.map (Joint.paid F.root)).sum := by
    intro T
    induction T with
    | nil => simp
    | cons i T ih =>
      intro v
      obtain ⟨s,u⟩ := List.cons_subset.mp v
      have q := pricePaid fr s;have l := ih u
      simp only [List.map_cons,List.sum_cons];rw [Joint.margin];omega
  have e := b positions (List.Subset.refl _)
  have v := paidSum fr
  have r : (positions.map (Joint.margin F.root)).sum ≤ unused F.root := by
    change _ ≤ kept F.root - (positions.map (feeAt (stage F.root))).sum
    omega
  have d := baseCost p
  rw [show positions = [0,1,2,3,4,5,6,7] by decide] at r d ⊢
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,toll] at r d ⊢
  omega

theorem exactMargin (p : Valid F) (s : i ∈ positions) (n : Joint.margin F.root i = 0) :
    Joint.fee (stage F.root) i = cost (W F i) := exactBase p.fr s n

end
end MC.Cut.Strip.Bundle
