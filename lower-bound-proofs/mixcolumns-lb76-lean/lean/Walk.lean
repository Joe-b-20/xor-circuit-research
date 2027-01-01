import Prices
import TraceCollect
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000
set_option maxRecDepth 6000

def onWires (A : Board) (vs : Word) := ∀ w ∈ A, w.1 ∈ vs
def targets (t : Bool) (gs : List Gate) (A : Board) :=
  ∀ x ∈ gs.map val, kind t x = K.boundary → ∃ r, (x,r) ∈ A ∧ oddMask r = true
def invoice (t : Bool) (gs : List Gate) := (gs.map (due t)).sum

theorem bundle_fst {v : Mask} {xs : Word} {w : Mask × Mask} (h : w ∈ bundle v xs) :
    w.1 = v ∧ w.2 ∈ xs := by
  obtain ⟨r,m,rfl⟩ := List.mem_map.mp h
  exact ⟨rfl,m⟩

theorem active {xs : Word} {r : Mask} (m : r ∈ xs) (p : oddMask r = true) :
    0 < k xs := by
  induction xs with
  | nil => simp at m
  | cons x xs ih =>
    rw [k_cons]
    rcases List.mem_cons.mp m with rfl|h
    · simp [bit,p];omega
    · have := ih h;omega

theorem tailVal {gs : List Gate} {x : Mask} (h : x ∈ gs.map val) : x ∈ wires gs :=
  List.mem_append.mpr (.inl h)

theorem billEE {gs : List Gate} {u : Int} {d : Test} (p : Bill gs d u) :
    ∃ e : Int, 0 ≤ e ∧ e ≤ Y gs ∧ u = 12*X gs + 4*Y gs + 6*e := by
  induction p with
  | nil => exact ⟨0,by decide,by decide,by decide⟩
  | @pay L d v g w _ ih =>
    obtain ⟨e,l,b,h⟩ := ih
    rw [show X (g::L) = oo g + X L by simp [X],
        show Y (g::L) = ee g + Y L by simp [Y]]
    refine ⟨e + (if w then ee g else 0),?_⟩
    unfold wt ee oo
    cases oddMask g.1 <;> cases oddMask g.2 <;> cases w <;> simp <;> omega

theorem helperGain (t : Bool) (v : Mask) (L : Word) :
    12*((k L : Int)/2) + 4*fcount L.length (k L) +
      3*((L.length : Int) * hFlag t v - 3*hFlag t v) ≤ gain v L.length (k L) := by
  have := k_le L
  unfold hFlag gain fcount
  rw [← kindOdd t v]
  cases kind t v <;> simp [K.odd,counted] <;> omega

def History (A B : Board) (gs ds : List Gate) :=
  ∃ U V, Flow A B gs ds U V ∧ ∀ x ∈ ds.map val, oddMask x = true → x ∈ U ++ side B

theorem walk (t : Bool) (gs : List Gate) (A : Board)
    (wf : wellFormed gs) (fr : Fresh gs) (on : onWires A (wires gs)) (tgt : targets t gs A) :
    ∃ B ds u w, Exchange A B gs ds u w ∧ onWires B inputs ∧
      ds.length + B.length ≤ gs.length + A.length ∧
      (ds.length + B.length = gs.length + A.length →
        invoice t gs + u + bank t A ≤ 12 * (gs.length : Int) + w + bank t B ∧
        (invoice t gs + u + bank t A = 12 * (gs.length : Int) + w + bank t B →
          w = 12*X ds + 10*Y ds ∧ 2*Y ds = load t gs + hBank t A - hBank t B) ∧
        load t gs + hBank t A - hBank t B ≤ 2*Y ds ∧
        12*X ds + 4*Y ds + 3*(load t gs + hBank t A - hBank t B) ≤ w ∧
        ∀ f, 2*(2*Y ds - (load t gs + hBank t A - hBank t B)) +
          6*(press t f gs + fBank t f A - fBank t f B) ≤
          12 * (gs.length : Int) + w + bank t B - (invoice t gs + u + bank t A)) ∧
      (ds.length + B.length = gs.length + A.length →
        ∃ U V, Flow A B gs ds U V ∧ ∀ x ∈ ds.map val, oddMask x = true → x ∈ U) := by
  induction gs generalizing A with
  | nil =>
    exact ⟨A,[],0,0,triv A,on,Nat.le_refl _,fun _ => by simp [invoice,X,Y,load,press],fun _ => ⟨[],[],Flow.perm (.refl _),by simp⟩⟩
  | cons g gs ih =>
    obtain ⟨⟨ha,hb⟩,wf⟩ := wf_cons.mp wf
    obtain ⟨fresh,fr⟩ := fr
    obtain ⟨xs,Q,h,rest⟩ := divide (val g) A
    have len := h.length_eq
    rw [List.length_append,bundle,List.length_map] at len
    have onQ : onWires Q (wires gs) := by
      intro w mw
      have z := on w (h.mem_iff.mpr (List.mem_append.mpr (.inr mw)))
      exact (List.mem_cons.mp z).resolve_left (rest _ mw)
    have tQ : targets t gs Q := by
      intro x mx bd
      obtain ⟨r,mr,o⟩ := tgt x (List.mem_cons_of_mem _ mx) bd
      refine ⟨r,?_,o⟩
      rcases List.mem_append.mp (h.mem_iff.mp mr) with b|k
      · have eq : x = val g := (bundle_fst b).1
        exact (fresh (eq ▸ tailVal mx)).elim
      exact k
    by_cases pos : 0 < xs.length
    · obtain ⟨r,L,n,par,p,xx,yy,⟨V,fl⟩,root⟩ := combo (val g) Q xs pos
      have step := ((p.before h).next (separate g.1 g.2 r Q))
      have first : Exchange A ((g.1,r)::(g.2,r)::Q) [g] L (wt g (oddMask r)) (gain (val g) xs.length (k xs)) := by
        simpa only [List.nil_append,Int.zero_add,Int.add_zero] using step
      have nxt : onWires ((g.1,r)::(g.2,r)::Q) (wires gs) := by
        intro w m
        rcases List.mem_cons.mp m with rfl|m
        · exact ha
        rcases List.mem_cons.mp m with rfl|m
        · exact hb
        exact onQ w m
      obtain ⟨B,ds,u,w,m,b,j,i,hist⟩ := ih _ wf fr nxt (by
        intro x mx bd
        obtain ⟨a,ma,o⟩ := tQ x mx bd
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ma),o⟩)
      have s := first.next m
      have bdpos (eq : kind t (val g) = K.boundary) : 0 < k xs := by
        obtain ⟨a,ma,o⟩ := tgt _ List.mem_cons_self eq
        rcases List.mem_append.mp (h.mem_iff.mp ma) with k|l
        · exact active (bundle_fst k).2 o
        exact (rest _ l rfl).elim
      refine ⟨B,ds++L,_,_,s,b,?_,?_,?_⟩
      rotate_left 2
      ·
        intro eq
        obtain ⟨U,W,tail,prev⟩ := hist (by simp only [List.length_cons,List.length_append] at *;omega)
        have firstFlow := (fl.before h).next (traceSplit g.1 g.2 r Q)
        have allFlow := firstFlow.next tail
        simp only [List.nil_append] at allFlow
        refine ⟨_,_,allFlow,?_⟩
        intro x m ox
        rw [List.map_append] at m
        rcases List.mem_append.mp m with old|new
        · exact List.mem_cons_of_mem _ (prev x old ox)
        rw [root _ new ox]
        exact List.mem_cons_self
      · simp only [List.length_cons,List.length_append] at *;omega
      intro eq
      have ihCost := i (by simp only [List.length_cons,List.length_append] at *;omega)
      have c := gateSum t g (oddMask r)
      have d := lowerGain t _ r _ pos par bdpos
      rw [bank_cons,bank_cons,hBank_cons,hBank_cons] at ihCost
      rw [bank_perm t h,bank_bundle,List.length_cons,hBank_perm t h,hBank_bundle,X_append,Y_append,load_cons,
        show invoice t (g::gs) = due t g + invoice t gs by simp [invoice]]
      constructor
      · omega
      unfold effort
      constructor
      · intro tight
        have tail := ihCost.2.1 (by omega)
        have group := d.2 (by omega)
        omega
      have delta := margin t _ r _ pos par bdpos
      constructor
      · omega
      constructor
      · have gBound := helperGain t (val g) xs
        omega
      intro f
      have tail := ihCost.2.2.2.2 f
      have group := delta.2 f
      rw [fBank_cons,fBank_cons] at tail
      rw [press_cons,fBank_perm t f h,fBank_bundle,excess]
      omega
    · have no := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos pos)
      subst xs
      have perm : A.Perm Q := h
      obtain ⟨B,ds,u,w,m,b,j,_,_⟩ := ih _ wf fr onQ tQ
      have s := ((drop g Q).before perm).next m
      refine ⟨B,_,_,_,s,b,?_,?_,?_⟩
      · simp only [List.length_append,List.length_nil,List.length_cons] at *;omega
      · intro eq;simp only [List.length_append,List.length_nil,List.length_cons] at *;omega

      · intro eq;simp only [List.length_append,List.length_nil,List.length_cons] at *;omega

#print axioms MC.Reverse.walk
end MC.Reverse
