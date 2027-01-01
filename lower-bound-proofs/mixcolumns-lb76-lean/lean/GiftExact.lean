import GiftTen
namespace MC.GiftTen
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

/-- Low nibble on stripe j-1, high nibble on j. -/
def spread (j n : Nat) : Mask :=
  ((List.range 8).map (fun b =>
    if n.testBit b then unit (j - 1 + 8 * (b % 4) + b/4) else 0)).foldl (· ^^^ ·) 0

def exampleGate (j : Nat) (g : Nat × Nat) : Gate := (spread j g.1,spread j g.2)
def gift (j : Nat) := spread j 53
def finalNine (j : Nat) := ([(8,53),(1,128),(2,32),(34,64),(98,129),(53,227),
    (61,129),(4,61),(57,64)] : List (Nat × Nat)).reverse.map (exampleGate j)
def fullTwelve (j : Nat) := finalNine j ++ ([(5,48),(16,32),(1,4)] : List (Nat × Nat)).map (exampleGate j)
def shortRows (j : Nat) := [row j,row (8+j),row (16+j),row (24+j)]

def check (p : Mask) : List Gate → Bool
  | [] => true
  | g::gs => (p::wires gs).contains g.1 && (p::wires gs).contains g.2 && check p gs

private theorem sound {p : Mask} {G : List Gate} (h : check p G) : WF p G := by
  induction G with
  | nil => trivial
  | cons g G ih =>
    simp only [check,Bool.and_eq_true,List.contains_iff_mem] at h
    exact ⟨h.1.1,h.1.2,ih h.2⟩

theorem attain {j : Nat} (b : j ∈ [2,5,6]) :
    WF (gift j) (finalNine j) ∧ shortRows j ⊆ gift j :: wires (finalNine j) ∧
    (finalNine j).length = 9 ∧ wellFormed (fullTwelve j) ∧ shortRows j ⊆ wires (fullTwelve j) ∧
    (fullTwelve j).length = 12 := by
  have h : ∀ k ∈ [2,5,6], check (gift k) (finalNine k) ∧
      shortRows k ⊆ gift k :: wires (finalNine k) ∧
      (finalNine k).length = 9 ∧ wellFormed (fullTwelve k) ∧ shortRows k ⊆ wires (fullTwelve k) ∧
      (fullTwelve k).length = 12 := by native_decide
  exact ⟨sound (h j b).1,(h j b).2⟩

/-- The two local prices are independently attained. There is no limit
on the value of the extra input in the lower bound. -/
theorem exactPrices {j : Nat} (b : j ∈ [2,5,6]) :
    (∀ p G, WF p G → shortRows j ⊆ p :: wires G → 9 ≤ G.length) ∧
    (∃ p G, WF p G ∧ shortRows j ⊆ p :: wires G ∧ G.length = 9) ∧
    (∀ G, wellFormed G → shortRows j ⊆ wires G → 12 ≤ G.length) ∧
    (∃ G, wellFormed G ∧ shortRows j ⊆ wires G ∧ G.length = 12) := by
  obtain ⟨w,c,n,t,d,l⟩ := attain b
  exact ⟨fun _ _ => nine b,⟨_,_,w,c,n⟩,fun _ => twelve b,⟨_,t,d,l⟩⟩

#print axioms exactPrices
end MC.GiftTen
