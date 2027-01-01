import TripleSaves
namespace MC.Cut.Strip.Fold.Triad
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h k : Gate} {X Y Z : Mask} {ρ : Mask → Mask}
variable {i j t r : Nat} {a d : Spot} {x y : Mask} {I : Word}

namespace ReaderCount

/- Compact reproofs of the box, slot and arrival facts used by FoldArms. -/
theorem acceptAll (m : g ∈ F) (a : g.1 ∈ box I j F) (b : g.2 ∈ box I j F)
    (d : dropHigh j) (v : val g &&& paidMask j = 0)
    (w : wellFormed F) (r : Fresh F) : val g ∈ box I j F := by
  induction F with
  | nil => contradiction
  | cons h F ih =>
    obtain ⟨⟨l,u⟩,s⟩ := wf_cons.mp w
    have old : ∀ x ∈ wires F, x ∈ box I j (h::F) → x ∈ box I j F := by
      intro x t o
      rw [box] at o;split at o
      · exact (List.mem_cons.mp o).resolve_left (fun e => r.1 (e ▸ t))
      exact o
    rcases List.mem_cons.mp m with eq|q
    · subst h
      have c : accept (box I j F) j g := by
        simp [accept,d,v,old _ l a,old _ u b]
      rw [box,if_pos c];exact List.mem_cons_self
    have z := allWires s q
    have e := ih q (old _ (z (by simp [eqn] : g.1 ∈ eqn g)) a)
      (old _ (z (by simp [eqn] : g.2 ∈ eqn g)) b) s r.2
    rw [box];split
    · exact List.mem_cons_of_mem _ e
    exact e

theorem slotsDistinct (p : Valid F) : (slots F).Nodup := by
  have z : positions.Nodup := List.nodup_range
  unfold Lens.slots
  generalize positions = L at *
  induction L with
  | nil => simp
  | cons i L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp z
    rw [List.flatMap_cons,List.nodup_append]
    refine ⟨injMapND ((gatesND p.fr).filter _) (by simp),ih b,?_⟩
    intro u w v r e
    obtain ⟨g,_,rfl⟩ := List.mem_map.mp w
    obtain ⟨j,l,q⟩ := List.mem_flatMap.mp r
    obtain ⟨h,_,rfl⟩ := List.mem_map.mp q
    exact a ((Prod.mk.inj e).1.symm ▸ l)

theorem allLow (p : Valid F) (s : t ∈ positions) (v : Ripple.InStripe F r t)
    (d : dropHigh j) (b : block j = r) (n : ¬Portals.view j t)
    (m : x ∈ wires F) (u : usedAt F (j-1) x) : x ∈ box (stage F) j F := by
  have l := (prevPlain d).2
  have a : j = 1 ∨ j = 4 := by simpa [dropHigh] using d
  have w : j ∈ positions := by rcases a with rfl|rfl <;> decide
  let P := fun x => usedAt F (j-1) x → x ∈ box (stage F) j F
  suffices P x from this u
  apply ancestors (P:=P) p.ok.1 _ _ m
  · exact fun _ y _ _ => (boxInfo _ _ _).1 ((stageInfo p.fr).1 y)
  intro g y f h z
  by_cases e : val g ∈ stage F
  · exact (boxInfo _ _ _).1 e
  obtain ⟨o,u⟩ := p.closed _ y _ l z
  apply acceptAll y (f o) (h u) d _ p.ok.1 p.fr
  have k := Portals.span p (Ripple.oneSpace t) v _ l ((blockEq d).trans b) _
    (tailVal (List.mem_map_of_mem y)) z e
  have eq := (viewLaw w s k).trans (if_neg n)
  have mask : Lens.window (j-1) &&& stripe j = 0 ∧ Lens.window j &&& stripe j = stripe j := by
    rcases a with rfl|rfl <;> decide
  rw [(freeAt a).2.1]
  unfold Flow.rest seeAt at eq;bv_decide

theorem noDuplicate (p : Valid F) (s : t ∈ positions) (v : Ripple.InStripe F r t)
    (m : a ∈ arrivals F r) (y : d ∈ arrivals F r) (eq : a.2 = d.2) : a = d := by
  have step (a d : Spot) (m : a ∈ arrivals F r) (y : d ∈ arrivals F r)
      (eq : a.2 = d.2) (l : dropHigh d.1) (k : a.1 = d.1-1) : False := by
    obtain ⟨g,u,b,nz⟩ := arrival.mp y
    have n : ¬Portals.view d.1 t := by
      intro h
      have w : seeAt d.1 (Portals.signal F d) = 0 := by
        unfold Portals.signal Flow.incoming rawIn Flow.rest seeAt
        split <;> split <;> bv_decide
      rw [viewLaw (List.mem_filter.mp u).1 s (v d y),if_pos h] at w
      exact nz w
    have use := used (arrival.mp m).2.1;rw [k,eq] at use
    have z := allLow p s v l b n (tailVal (List.mem_map_of_mem g)) use
    have := (List.mem_filter.mp u).2
    simp [privateAt,z] at this
  apply Prod.ext _ eq
  apply Classical.byContradiction;intro e
  obtain ⟨_,u,x,_⟩ := arrival.mp m
  obtain ⟨_,w,b,_⟩ := arrival.mp y
  rcases sameBlock (List.mem_filter.mp u).1 (List.mem_filter.mp w).1 e (x.trans b.symm)
    with ⟨o,h⟩|⟨o,h⟩
  · exact step a d m y eq o h
  exact step d a y m eq.symm o h


theorem goesOn (p : Valid F) (m : i ∈ usesAt F g) (h : Flow.rest i (val g) ≠ 0) :
    ∃ k ∈ F, val k ∉ stage F ∧ Child g k := by
  have n := nonstage m
  have path (y) (u : Leads F (val g) y) (w : val g ≠ y) :
      ∃ k ∈ F, val k ∉ stage F ∧ Child g k := by
    induction u with
    | here => contradiction
    | @via x k u a b ih =>
      by_cases e : val g = x
      · refine ⟨k,a,?_,b.imp (e.trans) (e.trans)⟩
        intro v
        have l := (stageInfo p.fr).2.2.2.1 k a v
        apply n;rw [e];exact b.elim (fun f => f.symm ▸ l.1) (fun f => f.symm ▸ l.2)
      exact ih e
  rcases of_decide_eq_true (used m) with ⟨y,o,u⟩|⟨z,⟨y,o,u⟩,c⟩
  · apply path y u;intro q
    apply h;rw [q,Flow.rest,Lens.dest (List.mem_filter.mp m).1 o];bv_decide
  apply path y u;intro q
  have l : dropHigh (i+1) := by rcases z with rfl|rfl <;> decide
  have t := (boxInfo (stage F) (i+1) F).2.1
  rw [if_pos l] at t
  have w := (t _ c).resolve_left n
  rw [q] at w
  have j : i+1 ∈ positions := by rcases z with rfl|rfl <;> decide
  have table : ∀ i ∈ positions, dropHigh i →
      (primary (col i)).all (fun y => y &&& paidMask i != 0) := by native_decide
  exact (bne_iff_ne.mp (List.all_eq_true.mp (table _ j l) y o)) w

theorem reader (p : Valid F) (b : Fold.Band F r t X) (m : a ∈ arrivals F r) :
    NextReader F X a.2 := by
  obtain ⟨mg,u,_,nz⟩ := arrival.mp m
  have s := (List.mem_filter.mp u).1
  have read : readsMask a.2 X := by
    have w := b.imports _ m
    unfold Portals.signal Flow.incoming at w;unfold readsMask
    have n := nonstage u;have st := b.st;have ne := b.ne
    rcases rawCases p s a.2.1 with e|⟨_,e⟩ <;> rcases rawCases p s a.2.2 with f|⟨_,f⟩
    · bv_decide
    · bv_decide
    · bv_decide
    have eq : val a.2 = X := by unfold val;bv_decide
    exact (n (eq.symm ▸ st)).elim
  refine ⟨mg,nonstage u,read,?_⟩
  intro Y v d j
  have l := b.st;have h := RankEdit.Pair.present p v
  have st : a.2.1 ∈ stage F ∧ a.2.2 ∈ stage F := by
    rcases read with rfl|rfl <;> rcases j with rfl|rfl <;> first | contradiction | exact ⟨l,h⟩ | exact ⟨h,l⟩
  apply goesOn p u
  unfold Flow.incoming rawIn at nz
  rw [if_pos st.1,if_pos st.2] at nz
  rwa [val,restXor]

end ReaderCount

theorem bandReaders (p : Valid F) (b : Fold.Band F r t X) : TwoReaders F X := by
  have lane : Ripple.InStripe F r t := fun a h => by rw [b.imports _ h];exact b.lane
  have nd : ((arrivals F r).map Prod.snd).Nodup := injMapND ((ReaderCount.slotsDistinct p).filter _)
    (fun _ h _ n y => ReaderCount.noDuplicate p b.pos lane h n y)
  obtain ⟨a,d,h⟩ : ∃ a d, arrivals F r = [a,d] := by
    have n := b.count
    match e : arrivals F r with
    | [a,d] => exact ⟨a,d,rfl⟩
    | [] | [_] | _::_::_::_ => simp [e] at n
  exact ⟨a.2,d.2,by simpa [h] using nd,ReaderCount.reader p b (by simp [h]),
    ReaderCount.reader p b (by simp [h])⟩


theorem ReaderCount.buildCube (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (s : t ∈ positions) (ha : localTo t X) (hb : localTo t Y) (hc : localTo t Z) :
    ∃ P, Build [] P ∧ stage F ⊆ top P ∧ cube X Y Z ⊆ top P ∧ Bundle.totalCost P ≤ kept F + 4 := by
  obtain ⟨P0,b0,i0,c0⟩ := start p
  have mx := RankEdit.Pair.present p ind.1
  have my := RankEdit.Pair.present p ind.2.1
  have mz := RankEdit.Pair.present p ind.2.2.1
  have a := Ripple.oneSpace t
  obtain ⟨P,b,up,myz,c⟩ := b0.extendBase (i0 my) (i0 mz) (laneOf s (a.add hb hc))
  have i := i0.trans up.base
  obtain ⟨Q,h,k,w,l⟩ := b.extendBase (i mx) (i my) (laneOf s (a.add ha hb))
  obtain ⟨R,r,u,z,d⟩ := h.extendBase (k.base (i mx)) (k.base (i mz)) (laneOf s (a.add ha hc))
  obtain ⟨S,e,v,y,f⟩ := r.extendBase (u.base w) (u.base (k.base (i mz)))
    (laneOf s (a.add (a.add ha hb) hc))
  have inc := i.trans (grow (grow k u) v).base
  refine ⟨S,e,inc,?_,by omega⟩
  intro x m
  simp only [cube,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.mem_cons_self
  · exact inc mx
  · exact inc my
  · exact inc mz
  · exact v.base (u.base w)
  · exact v.base z
  · exact (grow (grow k u) v).base myz
  exact y

/-- Three independent foreign operands on one ordinary stripe can be
removed in a single linear projection. Two readers cover the excess cost. -/
theorem allOnOne (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (s : t ∈ positions) (n : t ≠ 7) (x : localTo t X) (y : localTo t Y) (z : localTo t Z)
    (cover : ∀ r, ∀ a ∈ arrivals F r, Portals.signal F a = X ∨
      Portals.signal F a = Y ∨ Portals.signal F a = Z) (u : TwoReaders F X) : Charge F 10 := by
  have a := x;have b := y;have c := z
  have yz : Y ≠ Z := fun e => ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  have A := spreadEq s a;have B := spreadEq s b;have C := spreadEq s c
  obtain ⟨ne,k⟩ := ind.2.2.2
  unfold Portals.plane at k
  have m : X ≠ Z := by bv_decide
  have o : X ^^^ Y ^^^ Z ≠ 0 := by bv_decide
  have l := Ripple.oneSpace t
  have j := nonzero s (l.add (l.add a b) c) o
  rw [nibXor,nibXor] at j
  obtain ⟨f,v,h,⟨d,g,i⟩,out⟩ := chooseAxis t s _ _ _
    (nonzero s a ind.1.1) (nonzero s b ind.2.1.1) (nonzero s c ind.2.2.1.1)
    (fun e => ne (A.symm.trans ((congrArg (spread t) e).trans B)))
    (fun e => m (A.symm.trans ((congrArg (spread t) e).trans C)))
    (fun e => yz (B.symm.trans ((congrArg (spread t) e).trans C))) j
  have zero : squash t f v X = 0 ∧ squash t f v Y = 0 ∧ squash t f v Z = 0 := by
    simp only [squash,d,g,i,Bool.false_eq_true,↓reduceIte,erase]
    unfold localTo at a b c;bv_decide
  obtain ⟨P,w,inc,sup,cost⟩ := ReaderCount.buildCube p ind s a b c
  have diff : Delta P (squash t f v) := by
    intro x
    have e := out (nib t x)
    rw [A,B,C,projectPart s] at e
    rw [show squash t f v x ^^^ x = (x &&& stripe t) ^^^ (if dot f (nib t x) then spread t v else 0)
      by unfold squash erase;bv_decide]
    exact sup e
  have lin := squashLin s f v
  have pr := cubePrice t s n f v
  have save : 2 ≤ (F.filter (freeMap F (squash t f v))).length := by
    obtain ⟨k,h,ne,m,n⟩ := u
    have l := List.mem_filter.mpr ⟨m.1,ReaderCount.charge zero.1 m⟩
    have r := List.mem_filter.mpr ⟨n.1,ReaderCount.charge zero.1 n⟩
    exact subLen (show [k,h].Nodup by simp [ne])
      (show [k,h] ⊆ F.filter (freeMap F (squash t f v)) by simp [l,r])
  refine closed p lin w (squashImages p w s inc h) (single diff) ?_ (by omega)
  intro r j m
  rcases cover _ _ m with e|e|e <;> rw [e]
  · exact zero.1
  · exact zero.2.1
  exact zero.2.2

end
end MC.Cut.Strip.Fold.Triad
