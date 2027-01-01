import CutSound
import CutCheck
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 1800000
set_option maxRecDepth 7000
def nib (i : Nat) (x : Mask) : Nib :=
  BitVec.ofBool (x.getLsbD (i+24)) ++ BitVec.ofBool (x.getLsbD (i+16)) ++
  BitVec.ofBool (x.getLsbD (i+8)) ++ BitVec.ofBool (x.getLsbD i)
theorem nibXor (i : Nat) (x y : Mask) : nib i (x ^^^ y) = nib i x ^^^ nib i y := by
  simp only [nib,BitVec.getLsbD_xor];bv_decide
theorem nib0 (i : Nat) : nib i (0#32) = (0#4) := by simp [nib]
def localTo (i : Nat) (x : Mask) := (x &&& stripe i) = x
def Pure (x : Mask) := ∀ i ∈ positions, nib i x ≠ 0 → localTo i x
theorem extract (i : Nat) (h : i ∈ positions) (x y : Mask) (eq : nib i x = nib i y) :
    x &&& stripe i = y &&& stripe i := by
  have u := List.mem_range.mp h
  have e : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 := by omega
  unfold nib stripe at *
  rcases e with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> bv_decide

def tile (i j : Nat) (B : Board) : Tile :=
  (B.filter (fun p => nib i p.1 != 0)).map fun p => (nib i p.1,nib j p.2)
def view (i j : Nat) (B : Board) : Mat :=
  (nib j (pull B i),nib j (pull B (i+8)),nib j (pull B (i+16)),nib j (pull B (i+24)))
theorem see (i j : Nat) (B : Board) : mat (tile i j B) = view i j B := by
  have step (p : Mask × Mask) (C : Board) :
      view i j (p::C) = add (nib i p.1) (nib j p.2) (view i j C) := by
    have c (a : Bool) : nib j (if a then p.2 else 0) = if a then nib j p.2 else 0 := by
      cases a <;> simp [nib0]
    simp only [view,pull,List.foldr_cons,nibXor,c,add]
    generalize nib j p.2 = z
    simp only [nib,Prod.mk.injEq]
    bv_decide
  induction B with
  | nil => simp [view,mat,tile,pull,nib0]
  | cons p C ih =>
    rw [step, tile,List.filter_cons]
    split
    · exact congrArg (add (nib i p.1) (nib j p.2)) ih
    next no =>
      have z : nib i p.1 = 0 := Classical.byContradiction fun v => no (bne_iff_ne.mpr v)
      rw [z,←ih];simp [add,tile]

theorem nonzero (i j : Nat) (B : Board) : ∀ p ∈ tile i j B, p.1 ≠ 0 := by
  intro p m
  obtain ⟨q,h,rfl⟩ := List.mem_map.mp m
  exact bne_iff_ne.mp (List.mem_filter.mp h).2

theorem distinct {i j : Nat} {B : Board} (u : i ∈ positions) (nd : (primary B).Nodup)
    (pure : ∀ x ∈ primary B, Pure x) : ((tile i j B).map Prod.fst).Nodup := by
  induction B with
  | nil => exact List.nodup_nil
  | cons p B ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    have q : ∀ x ∈ primary B, Pure x := fun x m => pure x (List.mem_cons_of_mem _ m)
    rw [tile,List.filter_cons];split
    next z =>
      apply List.nodup_cons.mpr
      refine ⟨?_,ih b q⟩
      intro m
      obtain ⟨t,h,e⟩ := List.mem_map.mp m
      obtain ⟨w,k,rfl⟩ := List.mem_map.mp h
      obtain ⟨v,r⟩ := List.mem_filter.mp k
      have s : w.1 ∈ primary B := List.mem_map_of_mem (f:=Prod.fst) v
      have l := extract i u w.1 p.1 e
      rw [show w.1 &&& stripe i = w.1 from q _ s i u (bne_iff_ne.mp r),
          show p.1 &&& stripe i = p.1 from pure _ List.mem_cons_self i u (bne_iff_ne.mp z)] at l
      exact a (l ▸ s)
    exact ih b q
end MC.Cut
