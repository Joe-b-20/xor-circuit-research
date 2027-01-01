import CutSlice
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000

def book (i : Nat) (I : Word) := I.foldr (fun x d => flag (nib i x) ||| d) (0 : Dict)
theorem booked {I : Word} {x : Mask} (i : Nat) (m : x ∈ I) : inside (nib i x) (book i I) := by
  induction I with
  | nil => simp at m
  | cons y I ih =>
    change flag (nib i x) ||| (flag (nib i y) ||| book i I) = _
    rcases List.mem_cons.mp m with rfl|h
    · rw [←BitVec.or_assoc,BitVec.or_self];rfl
    have b := ih h
    unfold inside at b
    change _ = flag (nib i y) ||| book i I
    rw [←BitVec.or_assoc,BitVec.or_comm (flag (nib i x)),BitVec.or_assoc,b]

def bill (i : Nat) (I : Word) := cost (book i I)
def total (I : Word) := (positions.map fun i => bill i I).sum
def indicator (i : Nat) (x : Mask) : Nat := if nib i x = 0 then 0 else 1
def weight (x : Mask) := (positions.map fun i => indicator i x).sum

theorem tick {g : Gate} {I : Word} (a : g.1 ∈ I) (b : g.2 ∈ I) (i : Nat) :
    bill i (val g::I) ≤ indicator i (val g) + bill i I := by
  unfold indicator
  change cost (flag (nib i (val g)) ||| book i I) ≤ _ + cost (book i I)
  split
  next h => rw [h,show flag 0 = 0 by decide];simp
  rw [val,nibXor,Nat.add_comm]
  exact costStep _ _ _ (booked i a) (booked i b)

theorem sumTwo {α : Type} (X : List α) (f g h : α → Nat)
    (m : ∀ i ∈ X, f i ≤ g i + h i) :
    (X.map f).sum ≤ (X.map g).sum + (X.map h).sum := by
  induction X with
  | nil => simp
  | cons x X ih =>
    have a := m x List.mem_cons_self
    have b := ih fun _ j => m _ (List.mem_cons_of_mem _ j)
    simp only [List.map_cons,List.sum_cons];omega

theorem zeros {s : List Nat} (h : ∀ i ∈ s, i = 0) : s.sum = 0 := by
  induction s with
  | nil => rfl
  | cons x s ih => rw [List.sum_cons,h x List.mem_cons_self,ih (fun _ m => h _ (List.mem_cons_of_mem _ m)),Nat.zero_add]

theorem onlyPart {x : Mask} (h : Pure x) (s : List Nat) :
    s ⊆ positions → s.Nodup → (s.map fun i => indicator i x).sum ≤ 1 := by
  have one : ∀ i ∈ positions, ∀ j ∈ positions, i ≠ j → stripe i &&& stripe j = 0 := by native_decide
  induction s with
  | nil => simp
  | cons i s ih =>
    intro sub nd
    obtain ⟨m,u⟩ := List.cons_subset.mp sub
    obtain ⟨n,d⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.sum_cons]
    by_cases e : nib i x = 0
    · simpa [indicator,e] using ih u d
    have r : (s.map fun j => indicator j x).sum = 0 := by
      apply zeros
      intro k v
      obtain ⟨j,q,rfl⟩ := List.mem_map.mp v
      unfold indicator;split
      · rfl
      next z =>
        have a : x &&& stripe i = x := h i m e
        have b : x &&& stripe j = x := h j (u q) z
        have w := one i m j (u q) (fun eq => n (eq ▸ q))
        have l : x = 0 := by
          calc
            x = x &&& stripe i &&& stripe j := by rw [a,b]
            _ = 0 := by rw [BitVec.and_assoc,w];simp
        exact (e (by rw [l];exact nib0 i)).elim
    rw [r,Nat.add_zero];unfold indicator;split <;> decide
    
theorem onlyOne {x : Mask} (h : Pure x) : weight x ≤ 1 :=
  onlyPart h positions (List.Subset.refl _) (by decide)

theorem charges {I : Word} {G : List Gate} (wf : containsAll I G) (i : Nat) :
    bill i (G.map val ++ I) ≤ G.length + bill i I := by
  induction G with
  | nil => simp
  | cons g G ih =>
    obtain ⟨a,b,h⟩ := wf
    have m := tick (g:=g) a b i
    have u := ih h
    have w : indicator i (val g) ≤ 1 := by unfold indicator;split <;> decide
    rw [List.length_cons,List.map_cons,List.cons_append];omega

theorem prefixCost {G : List Gate} (wf : containsAll inputs G)
    (pure : ∀ x ∈ G.map val, Pure x) : total (wires G) ≤ G.length := by
  induction G with
  | nil => exact (show total (wires []) ≤ 0 by native_decide)
  | cons g G ih =>
    obtain ⟨a,b,u⟩ := wf
    have m := ih u (fun _ v => pure _ (List.mem_cons_of_mem _ v))
    have v := onlyOne (pure _ List.mem_cons_self)
    have d : total (val g::wires G) ≤ weight (val g) + total (wires G) :=
      sumTwo _ _ _ _ (fun i _ => tick (g:=g) a b i)
    rw [wires_cons,List.length_cons];omega
end MC.Cut
