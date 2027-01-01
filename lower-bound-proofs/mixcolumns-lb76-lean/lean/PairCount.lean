import EightPairs
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}
/-- High component determined by the low component on both active inputs and terminals. -/
def canonical (l : Nib) : Nib :=
  if l = 3 ∨ l = 14 then 3 else if l = 6 ∨ l = 13 then 6 else
  if l = 12 ∨ l = 11 then 12 else if l = 9 ∨ l = 7 then 9 else 0

def residual (x : Mask) := nib 7 x ^^^ canonical (nib 0 x ^^^ nib 3 x)

theorem terminalResidual (t : Triple.terminal g) : residual (val g) = 0 := by
  have check : ∀ a b : Nib, MC.Side.targets.contains (a ++ b) → a ^^^ canonical b = 0 := by native_decide
  simp only [Triple.terminal,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,face] at t
  unfold residual
  rcases t.2 with ⟨z,m⟩|⟨z,m⟩
  · rw [z,show ∀ a : Nib, a ^^^ 0 = a by native_decide];exact check _ _ m
  · rw [z,show ∀ a : Nib, 0 ^^^ a = a by native_decide];exact check _ _ m

theorem quietAdd (u : Triple.quiet y) :
    act (x ^^^ y) = act x ∧ nib 0 (x ^^^ y) = nib 0 x ∧
    nib 3 (x ^^^ y) = nib 3 x ∧ nib 7 (x ^^^ y) = nib 7 x := by
  simp only [Triple.quiet,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at u
  unfold act Triple.high stripe at u
  unfold act stripe nib
  bv_decide

theorem residualSource (p : Valid F) (m : x ∈ wires F) (q : act x) (b : residual x ≠ 0) :
    ∃ g ∈ F.filter Triple.helper, nib 0 (val g) = nib 0 x ∧ nib 3 (val g) = nib 3 x ∧
      nib 7 (val g) = nib 7 x := by
  let P (x : Mask) := act x → residual x ≠ 0 →
    ∃ g ∈ F.filter Triple.helper, nib 0 (val g) = nib 0 x ∧ nib 3 (val g) = nib 3 x ∧
      nib 7 (val g) = nib 7 x
  have push (x y : Mask) (a : P x) (e : Triple.quiet y) : P (x ^^^ y) := by
    unfold P residual
    obtain ⟨w,u,v,t⟩ := quietAdd (x:=x) e
    rw [w,u,v,t]
    exact a
  suffices P x from this q b
  apply ancestors (P:=P) p.ok.1 _ _ m
  · intro y v _ u bad
    have test : inputs.all (fun z => decide (act z → residual z = 0)) := by native_decide
    exact (bad (of_decide_eq_true (List.all_eq_true.mp test _ v) u)).elim
  intro g v l r
  by_cases a : Triple.quiet g.2
  · exact push _ _ l a
  by_cases c : Triple.quiet g.1
  · rw [val,BitVec.xor_comm]
    exact push _ _ r c
  intro u bad
  have t : ¬ Triple.terminal g := fun h => bad (terminalResidual h)
  have e : Triple.helper g := by simp [Triple.helper,Triple.live,Triple.feed,u,a,c,t]
  exact ⟨g,List.mem_filter.mpr ⟨v,e⟩,rfl,rfl,rfl⟩

def crossDiff (L : List Nib) : List Nib :=
  (L.filter parity).flatMap fun x => (0 :: L.filter (fun y => !parity y)).map fun y => x ^^^ y

theorem cap (L : List Nib) (s : L.length ≤ 4) : (crossDiff L).length ≤ 6 := by
  let D := L.filter (fun y => !parity y)
  have e (T : List Nib) : (T.flatMap (fun x => (0 :: D).map fun y => x ^^^ y)).length =
      T.length * (D.length + 1) := by
    induction T with
    | nil => simp
    | cons a T ih =>
      rw [List.flatMap_cons,List.length_append,ih,List.length_map,List.length_cons,List.length_cons,Nat.add_mul]
      omega
  have part (T : List Nib) :
      (T.filter parity).length + (T.filter (fun y => !parity y)).length = T.length := by
    induction T with
    | nil => rfl
    | cons a T ih => cases t : parity a <;> simp [t] <;> omega
  have eq : (L.filter parity).length + D.length = L.length := part _
  unfold crossDiff
  rw [e]
  have : (L.filter parity).length = 0 ∨ (L.filter parity).length = 1 ∨ (L.filter parity).length = 2 ∨
      (L.filter parity).length = 3 ∨ (L.filter parity).length = 4 := by omega
  rcases this with a|a|a|a|a <;> rw [a] <;> omega

theorem crossMem {L : List Nib} {a b : Nib} (ma : a ∈ 0 :: L) (mb : b ∈ 0 :: L)
    (o : parity (a ^^^ b)) : a ^^^ b ∈ crossDiff L := by
  have sided (x y : Nib) (u : x ∈ 0 :: L) (v : y ∈ 0 :: L) (hx : parity x)
      (hy : parity y = false) : x ^^^ y ∈ crossDiff L := by
    have a : x ∈ L := (List.mem_cons.mp u).resolve_left (by intro h;subst x;contradiction)
    have b : y ∈ 0 :: L.filter (fun z => !parity z) := by
      rcases List.mem_cons.mp v with rfl|m
      · simp
      · exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨m,by simp [hy]⟩)
    exact List.mem_flatMap.mpr ⟨x,List.mem_filter.mpr ⟨a,hx⟩,List.mem_map_of_mem b⟩
  have c : (parity a ∧ parity b = false) ∨ (parity b ∧ parity a = false) := by
    unfold parity at o ⊢
    bv_decide
  rcases c with ⟨u,v⟩|⟨u,v⟩
  · exact sided a b ma mb u v
  · rw [BitVec.xor_comm];exact sided b a mb ma u v

/-- Any set of low pairs supporting all eight differences uses at least five helpers. -/
theorem fiveSpread (p : Valid F) (C : Nib → Nib → Bool)
    (cover : ∀ a : Nib, parity a → ∃ x ∈ wires F, ∃ y ∈ wires F,
        act x ∧ act y ∧ nib 0 x = nib 0 y ∧ nib 3 x = nib 3 y ∧
        nib 7 x ^^^ nib 7 y = a ∧ C (nib 0 x) (nib 3 x)) :
    5 ≤ (F.filter (tagged 0 3 C)).length := by
  let L := (F.filter (tagged 0 3 C)).map fun g => residual (val g)
  have src (x) (m : x ∈ wires F) (u : act x) (w : C (nib 0 x) (nib 3 x)) : residual x ∈ 0 :: L := by
    by_cases z : residual x = 0
    · simp [z]
    obtain ⟨g,t,a,b,c⟩ := residualSource p m u z
    obtain ⟨mg,hg⟩ := List.mem_filter.mp t
    exact List.mem_cons_of_mem _ (List.mem_map.mpr
      ⟨g,List.mem_filter.mpr ⟨mg,by simp [tagged,hg,a,b,w]⟩,by simp [residual,a,b,c]⟩)
  let T : List Nib := [1,2,4,8,7,11,13,14]
  have subset : T ⊆ crossDiff L := by
    intro a m
    have o := List.all_eq_true.mp (by native_decide : T.all parity) a m
    obtain ⟨x,mx,y,my,u,v,i,j,h,q⟩ := cover a o
    have r : a = residual x ^^^ residual y := by
      unfold residual
      rw [i,j,←h]
      bv_decide
    rw [r] at o ⊢
    rw [i,j] at q
    exact crossMem (src x mx u (by rwa [i,j])) (src y my v q) o
  have lo := subLen (by native_decide : T.Nodup) (fun _ h => subset h)
  change 8 ≤ _ at lo
  apply Nat.le_of_not_gt
  intro bad
  have lim := cap L (by simp [L];omega)
  omega

theorem pairEscapes (p : Valid F) (d : (F.filter highOnly).length ≤ 4)
    (C : Nib → Nib → Bool) (size : (F.filter (tagged 0 3 C)).length ≤ 4) :
    ∃ x ∈ wires F, ∃ y ∈ wires F, act x ∧ act y ∧ nib 0 x = nib 0 y ∧ nib 3 x = nib 3 y ∧
        parity (nib 7 x ^^^ nib 7 y) ∧ C (nib 0 x) (nib 3 x) = false := by
  apply Classical.byContradiction
  intro bad
  apply Nat.not_le_of_lt (show (F.filter (tagged 0 3 C)).length < 5 by omega)
  apply fiveSpread p C
  intro a o
  obtain ⟨x,mx,y,my,u,v,i,j,h⟩ := eightPairs p d a o
  refine ⟨x,mx,y,my,u,v,i,j,h,?_⟩
  cases t : C (nib 0 x) (nib 3 x)
  · exact (bad ⟨x,mx,y,my,u,v,i,j,by rwa [h],t⟩).elim
  · rfl
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
