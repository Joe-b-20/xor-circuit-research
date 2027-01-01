import Finish
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500

def rows (t : Bool) := if t then (List.range 32).map col else outputs
def start (t : Bool) : Board := (rows t).zip inputs
def stop (t : Bool) : Board := (start (!t)).map Prod.swap
def billKey (t : Bool) := left (start t) ⊻ left (stop t)
def Run (t : Bool) (gs : List Gate) := wellFormed gs = true ∧ core t ⊆ wires gs

theorem dualKey (t : Bool) : right (start t) ⊻ right (stop t) = billKey (!t) := by
  have l (A : Board) : left (A.map Prod.swap) = right A := by
    funext x;simp [left,right,List.foldr_map]
  have r (A : Board) : right (A.map Prod.swap) = left A := by
    funext x;simp [left,right,List.foldr_map]
  rw [billKey,stop,stop,r,l,Bool.not_not,commute]

theorem endpoints (t : Bool) :
    primary (start t) = rows t ∧ side (start t) = inputs ∧
    primary (stop t) = inputs ∧ side (stop t) = rows (!t) ∧
    (start t).length = 32 ∧ (stop t).length = 32 ∧
    (core t).Nodup ∧ bank t (start t) = 96 ∧
    ((start t).all fun w => oddMask w.2) = true ∧
    ((stop t).all fun w => oddMask w.2) = true ∧
    ((List.range 32).all fun i => pull (start t) i == pull (stop t) i) = true := by
  cases t <;> native_decide

theorem matrix_ok (t : Bool) (i : Nat) : pull (start t) i = pull (stop t) i := by
  by_cases m : i < 32
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,h⟩ := endpoints t
    exact beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_range.mpr m))
  · have z (A : Board) : pull A i = 0 :=
      vanish (fun w _ => BitVec.getLsbD_of_ge w.1 i (Nat.le_of_not_lt m))
    rw [z,z]

theorem fresh_outside {gs : List Gate} (fr : Fresh gs) : ∀ x ∈ gs.map val, x ∉ inputs := by
  induction gs with
  | nil => simp
  | cons g gs ih =>
    obtain ⟨fresh,r⟩ := fr
    intro x m
    rcases List.mem_cons.mp m with rfl|h
    · exact fun i => fresh (List.mem_append.mpr (.inr i))
    exact ih r x h

theorem endpointH (t : Bool) : hBank t (start t) = 0 := by cases t <;> native_decide
theorem finalH (t : Bool) {Q : Board} (b : onWires Q inputs) : hBank t Q = 0 := by
  induction Q with
  | nil => rfl
  | cons w Q ih =>
    obtain ⟨x,y⟩ := w
    have h : kind t x = K.boundary := (kindB t _).mpr (List.mem_append.mpr (.inl (b _ List.mem_cons_self)))
    rw [hBank_cons,ih (fun p m => b _ (List.mem_cons_of_mem _ m))]
    simp [hFlag,counted,h]

/-- For f selecting a subset of the boundary, sum its use counts (including
the terminal uses) and subtract two for every selected signal. -/
def pressure (t : Bool) (f : Test) (gs : List Gate) :=
  press t f gs + fBank t f (start t) - 2*fBank t f (stop t)

theorem transposeTraced {t : Bool} {gs : List Gate} (ok : Run t gs) (fr : Fresh gs) :
    ∃ ds u v, Run (!t) ds ∧ (ds.length = gs.length → History (start t) (stop t) gs ds) ∧ Bill gs (billKey t) u ∧ Bill ds (billKey (!t)) v ∧
      ds.length ≤ gs.length ∧
      (ds.length = gs.length → invoice t gs + u ≤ 12 * (gs.length : Int) + v ∧
        (invoice t gs + u = 12 * (gs.length : Int) + v →
          v = 12*X ds + 10*Y ds ∧ 2*Y ds = load t gs) ∧
        load t gs ≤ 2*Y ds ∧
        12*X ds + 4*Y ds + 3*load t gs ≤ v ∧
        ∀ f, 2*(2*Y ds - load t gs) + 6*pressure t f gs ≤
           12 * (gs.length : Int) + v - (invoice t gs + u)) := by
  obtain ⟨ps,ss,pe,se,ls,le,nd,bal,os,oe,_⟩ := endpoints t
  have on : onWires (start t) (wires gs) := by
    intro w h
    have a : w.1 ∈ primary (start t) := List.mem_map.mpr ⟨w,h,rfl⟩
    rw [ps] at a
    exact ok.2 (List.mem_append.mpr (.inr a))
  have tgt : targets t gs (start t) := by
    intro x hx b
    have mb : x ∈ inputs ++ rows t := (kindB t x).mp b
    have a : x ∈ primary (start t) := ps.symm ▸ (List.mem_append.mp mb).resolve_left (fresh_outside fr x hx)
    obtain ⟨⟨u,r⟩,m,rfl⟩ := List.mem_map.mp a
    exact ⟨r,m,List.all_eq_true.mp os _ m⟩
  obtain ⟨Q,L,u,v,w,b,n,h,hist⟩ := walk t gs (start t) ok.1 fr on tgt
  have bq : onWires Q (primary (stop t)) := pe.symm ▸ b
  have ne : (primary (stop t)).Nodup := pe.symm ▸ (List.nodup_append.mp nd).1
  obtain ⟨M,k,z,⟨U,W,last,root⟩,l,d⟩ := finish t Q (stop t) bq (by rw [pe];exact List.Subset.refl _) ne
    (List.all_eq_true.mp oe) (fun i => (w.matrix i).symm.trans (matrix_ok t i))
  have e := w.next z
  rw [List.append_nil,Int.add_zero] at e
  obtain ⟨wf,out,_⟩ := e.build [] rfl (by rw [ss]; exact List.Subset.refl _)
  rw [List.append_nil] at wf out
  rw [se] at out
  have back := e.back
  rw [dualKey] at back
  refine ⟨M++L,u,v+k,⟨wf,?_⟩,?_,e.forward,back,?_,?_⟩
  · intro x m
    rcases List.mem_append.mp m with i|r
    · exact List.mem_append.mpr (.inr i)
    exact out r
  · intro eq
    rw [List.length_append] at eq
    obtain ⟨R,V,first,mid⟩ := hist (by omega)
    have eu := nilRecord last.front
    subst U
    have allFlow := first.next last
    simp only [List.append_nil] at allFlow
    refine ⟨_,_,allFlow,?_⟩
    intro x a ox
    rw [List.map_append] at a
    rcases List.mem_append.mp a with u|v
    · exact List.mem_append.mpr (.inr (by simpa using root _ u ox))
    exact List.mem_append.mpr (.inl (mid _ v ox))
  · rw [List.length_append];omega
  intro eq
  rw [List.length_append] at eq
  have price := h (by omega)
  rw [endpointH,finalH t b] at price
  rw [X_append,Y_append]
  constructor
  · omega
  constructor
  · intro tight
    have first := price.2.1 (by omega)
    have last := d.2.1 (by omega)
    omega
  constructor
  · omega
  constructor
  · obtain ⟨_,_,_,_⟩ := billEE z.back
    omega
  intro f
  have step := price.2.2.2.2 f
  have endStep := d.2.2.2 f
  unfold pressure
  omega

theorem transpose {t : Bool} {gs : List Gate} (ok : Run t gs) (fr : Fresh gs) :
    ∃ ds u v, Run (!t) ds ∧ Bill gs (billKey t) u ∧ Bill ds (billKey (!t)) v ∧
      ds.length ≤ gs.length ∧
      (ds.length = gs.length → invoice t gs + u ≤ 12 * (gs.length : Int) + v ∧
        (invoice t gs + u = 12 * (gs.length : Int) + v →
          v = 12*X ds + 10*Y ds ∧ 2*Y ds = load t gs) ∧
        load t gs ≤ 2*Y ds ∧
        ∀ f, 2*(2*Y ds - load t gs) + 6*pressure t f gs ≤
           12 * (gs.length : Int) + v - (invoice t gs + u)) := by
  obtain ⟨ds,u,v,a,_,b,c,d,e⟩ := transposeTraced ok fr
  refine ⟨ds,u,v,a,b,c,d,?_⟩
  intro eq
  obtain ⟨l,j,k,_,h⟩ := e eq
  exact ⟨l,j,k,h⟩

#print axioms MC.Reverse.transpose
end MC.Reverse
