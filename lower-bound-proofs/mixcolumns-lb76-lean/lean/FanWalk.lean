import Pressure
import Double
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 5000000
set_option maxRecDepth 7500

def fanFee (a : Nat) : Int := max 0 (((a : Int) - 2) / 2)

def fan (gs : List Gate) (A : Board) : Int :=
  ((gs.map val).map fun x => fanFee ((primary A).count x + (uses gs).count x)).sum

theorem countBundle (v x : Mask) (xs : Word) :
    (primary (bundle v xs)).count x = if v = x then xs.length else 0 := by
  induction xs with
  | nil => simp [primary,bundle]
  | cons y ys ih =>
    change (v :: primary (bundle v ys)).count x = _
    rw [List.count_cons,ih]
    by_cases e : v = x <;> simp [e]

theorem fanStep {g : Gate} {gs : List Gate} {A Q : Board} {xs : Word}
    (wf : wellFormed (g::gs)) (fr : Fresh (g::gs))
    (p : A.Perm (bundle (val g) xs ++ Q)) (rest : ∀ w ∈ Q, w.1 ≠ val g) (r : Mask) :
    fan (g::gs) A = fanFee xs.length + fan gs ((g.1,r)::(g.2,r)::Q) := by
  have cnt (x : Mask) : (primary A).count x =
      (if val g = x then xs.length else 0) + (primary Q).count x := by
    rw [primary,(p.map Prod.fst).count_eq,List.map_append,List.count_append]
    rw [←primary,countBundle];rfl
  have z : val g ∉ primary Q := by
    intro m
    obtain ⟨w,j,e⟩ := List.mem_map.mp m
    exact rest _ j e
  have y : val g ∉ uses (g::gs) := by
    intro m
    have a : ∀ x ∈ uses (g::gs), x ∈ wires gs := by
      obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
      intro x i
      change x ∈ g.1 :: g.2 :: uses gs at i
      rcases List.mem_cons.mp i with e|i
      · exact e.symm ▸ l
      rcases List.mem_cons.mp i with e|i
      · exact e.symm ▸ r
      exact usedWire w i
    exact fr.1 (a _ m)
  unfold fan
  simp only [List.map_cons,List.sum_cons]
  rw [cnt,if_pos rfl,List.count_eq_zero_of_not_mem z,List.count_eq_zero_of_not_mem y,
      Nat.add_zero]
  congr 2
  apply List.map_congr_left
  intro x m
  have ne : val g ≠ x := by intro e; exact fr.1 (e.symm ▸ tailVal m)
  rw [cnt,if_neg ne]
  change fanFee (0 + (primary Q).count x + (g.1 :: g.2 :: uses gs).count x) =
    fanFee ((g.1 :: g.2 :: primary Q).count x + (uses gs).count x)
  simp only [List.count_cons]
  congr 1;omega

theorem fanFee_le (xs : Word) : fanFee xs.length ≤ fcount xs.length (k xs) := by
  have := k_le xs
  unfold fanFee fcount
  omega

theorem walkFan (t : Bool) (gs : List Gate) (A : Board)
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
      (ds.length + B.length = gs.length + A.length → fan gs A ≤ Y ds) ∧
      (ds.length + B.length = gs.length + A.length →
        ∃ U V, Flow A B gs ds U V ∧ ∀ x ∈ ds.map val, oddMask x = true → x ∈ U) := by
  induction gs generalizing A with
  | nil =>
    exact ⟨A,[],0,0,triv A,on,Nat.le_refl _,fun _ => by simp [invoice,X,Y,load,press],fun _ => by simp [fan,Y],fun _ => ⟨[],[],Flow.perm (.refl _),by simp⟩⟩
  | cons g gs ih =>
    have wf0 := wf
    have fr0 := fr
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
      obtain ⟨B,ds,u,w,m,b,j,i,fanh,hist⟩ := ih _ wf fr nxt (by
        intro x mx bd
        obtain ⟨a,ma,o⟩ := tQ x mx bd
        exact ⟨_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ma),o⟩)
      have s := first.next m
      have bdpos (eq : kind t (val g) = K.boundary) : 0 < k xs := by
        obtain ⟨a,ma,o⟩ := tgt _ List.mem_cons_self eq
        rcases List.mem_append.mp (h.mem_iff.mp ma) with k|l
        · exact active (bundle_fst k).2 o
        exact (rest _ l rfl).elim
      refine ⟨B,ds++L,_,_,s,b,?_,?_,?_,?_⟩
      rotate_left 2
      · intro eq
        have fi := fanh (by simp only [List.length_cons,List.length_append] at *;omega)
        rw [fanStep wf0 fr0 h rest r,Y_append,yy]
        have := fanFee_le xs
        omega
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
      obtain ⟨B,ds,u,w,m,b,j,_,_,_⟩ := ih _ wf fr onQ tQ
      have s := ((drop g Q).before perm).next m
      refine ⟨B,_,_,_,s,b,?_,?_,?_,?_⟩
      · simp only [List.length_append,List.length_nil,List.length_cons] at *;omega
      · intro eq;simp only [List.length_append,List.length_nil,List.length_cons] at *;omega
      · intro eq;simp only [List.length_append,List.length_nil,List.length_cons] at *;omega

      · intro eq;simp only [List.length_append,List.length_nil,List.length_cons] at *;omega

theorem transposeFan {t : Bool} {gs : List Gate} (ok : Run t gs) (fr : Fresh gs) :
    ∃ ds u v, Run (!t) ds ∧ (ds.length = gs.length → History (start t) (stop t) gs ds) ∧ Bill gs (billKey t) u ∧ Bill ds (billKey (!t)) v ∧
      ds.length ≤ gs.length ∧ (ds.length = gs.length → fan gs (start t) ≤ Y ds) ∧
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
  obtain ⟨Q,L,u,v,w,b,n,h,fanh,hist⟩ := walkFan t gs (start t) ok.1 fr on tgt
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
  refine ⟨M++L,u,v+k,⟨wf,?_⟩,?_,e.forward,back,?_,?_,?_⟩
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
  · intro eq
    rw [List.length_append] at eq
    have := fanh (by omega)
    rw [Y_append]
    have := (Y_range M).1
    omega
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

end MC.Reverse
