import RelayFloor
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
open Classical
/-- A gate is reserved for the pair when its value contains a bit of the
donor stripe, or spans two stripes in the pair's window. -/
def claim (r : Nat) (x : Mask) :=
  (x &&& stripe r != 0) || !singleLane (seeAt (r+1) x)

theorem windowPair (a : r = 0 ∨ r = 3) :
    r ∈ positions ∧ r+1 ∈ positions ∧ block (r+1) = r ∧
    Lens.window (r+1) = Lens.window r ||| stripe (r+1) ∧ Lens.window r &&& stripe (r+1) = 0 ∧
    (∀ j ∈ positions, block j ≠ r → Lens.window j &&& stripe r = 0) := by
  rcases a with rfl|rfl <;> native_decide

theorem oneView (a : r = 0 ∨ r = 3) (u : Pure x) :
    (seeAt r x = x ∨ seeAt r x = 0) ∧ (seeAt r x ≠ 0 → nib (r+1) x = 0) := by
  obtain ⟨s,t,_,_,e,_⟩ := windowPair a
  by_cases h : seeAt r x = 0
  · simp [h]
  have k := Lens.intact s u h
  exact ⟨.inl k,fun _ => nibEmpty t (by unfold seeAt at k;bv_decide)⟩

theorem unclaimed (a : r = 0 ∨ r = 3) (u : ¬claim r x) :
    Pure (seeAt r x) ∧ seeAt r x &&& stripe r = 0 ∧
    (seeAt r x ≠ 0 → nib (r+1) x = 0) := by
  obtain ⟨s,t,_,d,e,_⟩ := windowPair a
  have h : x &&& stripe r = 0 ∧ singleLane (seeAt (r+1) x) := by simpa [claim] using u
  have y := singleOK h.2
  have z : seeAt r (seeAt (r+1) x) = seeAt r x := by unfold seeAt;bv_decide
  refine ⟨?_,by unfold seeAt;bv_decide,?_⟩
  · rcases (oneView a y).1 with k|k
    · rwa [←z,k]
    rw [←z,k];exact singleOK (by decide)
  intro m
  have k := (oneView a y).2 (by rwa [z])
  have n : nib (r+1) (x ^^^ seeAt (r+1) x) = 0 := nibEmpty t (by unfold seeAt;bv_decide)
  rw [nibXor,k] at n;simpa using n

def startPair (F : List Gate) (r : Nat) :=
  (0:Mask)::(inputs ++ (((F.map val).filter fun x => !claim r x).map (seeAt r)))

theorem sourcePair (a : r = 0 ∨ r = 3) (m : x ∈ startPair F r) :
    Pure x ∧ (x ∈ inputs ∨ x &&& stripe r = 0) := by
  rcases List.mem_cons.mp m with rfl|m
  · exact ⟨singleOK (by decide),.inr (by simp)⟩
  rcases List.mem_append.mp m with k|k
  · exact ⟨pureInputs _ k,.inl k⟩
  obtain ⟨y,h,rfl⟩ := List.mem_map.mp k
  have w := unclaimed a (x:=y) (by simpa using (List.mem_filter.mp h).2)
  exact ⟨w.1,.inr w.2.1⟩

def spansHigh (r : Nat) (K : List Nib) (x : Mask) :=
  seeAt r x ≠ 0 → ∀ f : Nib, (∀ u ∈ K, dot f u = false) → dot f (nib (r+1) x) = false

theorem spansHigh.more {L K : List Nib} (u : spansHigh r K x) (m : K ⊆ L) : spansHigh r L x :=
  fun e f h => u e f (fun _ v => h _ (m v))

theorem inputPair (a : r = 0 ∨ r = 3) (m : x ∈ inputs) :
    seeAt r x ∈ startPair F r ∧ spansHigh r [] x := by
  have h := oneView a (pureInputs _ m)
  constructor
  · rcases h.1 with e|e <;> rw [e]
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ m)
    exact List.mem_cons_self
  intro k f _;rw [h.2 k];simp [dot]

theorem rankPair (a : r = 0 ∨ r = 3) {K : List Nib}
    (m : ∀ x ∈ primary (col (r+1)), spansHigh r K x) : 4 ≤ K.length := by
  have hit : ∀ r ∈ [0,3], ∀ f : Nib, f ≠ 0 →
      (primary (col (r+1))).any fun x => seeAt r x != 0 && dot f (nib (r+1) x) := by native_decide
  have orth : ∀ a b c : Nib, keys.any fun f => f != 0 && !dot f a && !dot f b && !dot f c :=
    by native_decide
  apply Nat.le_of_not_gt;intro n
  have u : ∃ i j k, K ⊆ [i,j,k] := by
    revert n;match K with
    | [] => exact fun _ => ⟨0,0,0,by simp⟩
    | [i] => exact fun _ => ⟨i,0,0,by simp⟩
    | [i,j] => exact fun _ => ⟨i,j,0,by simp⟩
    | [i,j,k] => exact fun _ => ⟨i,j,k,List.Subset.refl _⟩
    | _::_::_::_::_ => intro n;simp at n;omega
  obtain ⟨i,j,k,l⟩ := u
  obtain ⟨f,_,h⟩ := List.any_eq_true.mp (orth i j k)
  simp only [Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at h
  obtain ⟨x,v,e⟩ := List.any_eq_true.mp (hit r (by simpa using a) f h.1.1.1)
  obtain ⟨d,z⟩ := Bool.and_eq_true_iff.mp e
  have t := m _ v (bne_iff_ne.mp d) f (by
    intro y b;rcases (by simpa only [List.mem_cons,List.not_mem_nil,or_false] using l b :
      y=i ∨ y=j ∨ y=k) with rfl|rfl|rfl;exact h.1.1.2;exact h.1.2;exact h.2)
  simp [t] at z

end
end MC.Cut.Strip.Fold
