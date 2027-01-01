import TrailExit
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask}
def Oriented (F : List Gate) (T : Mask) (g : Gate) (i j : Nat) :=
  g ∈ F ∧ 1 < weightAt F g ∧ i ∈ usesAt F g ∧ j ∈ usesAt F g ∧ i ≠ j ∧ Split T i j g

theorem orient (q : Exact F T r) (m : g ∈ F) (e : 1 < weightAt F g) :
    ∃ i j, Oriented F T g i j := by
  obtain ⟨i,j,s,t,n,d,_⟩ := q.two m e
  exact ⟨i,j,m,e,s,t,n,d⟩

theorem regionMark (q : Exact F T r) (w : Mark F t a) : block a.1 = r := by
  apply Classical.byContradiction;intro b
  apply q.clean (List.mem_filter.mp w.2.1).1 b
  exact ⟨_,_,w.1,w.2.1,rfl,fun h => visible h w.2.2.2 w.2.2.1⟩

theorem Oriented.outside (v : Oriented F T g i j) (w : T.getLsbD t) : Mark F t (i,g) := by
  have l := v.2.2.2.2.2.1
  have e : (rest i (val g)).getLsbD t := by rw [l];exact w
  exact ⟨v.1,v.2.2.1,restBit.mp e⟩

theorem align (q : Exact F T r) (v : Oriented F T g i j) (a : h ∈ F) (d : 1 < weightAt F h)
    (e : Child h g) : Oriented F T h (place F (val h) i) (place F (val h) j) := by
  obtain ⟨s,b,z,y,u,n,f⟩ := v
  obtain ⟨t,w⟩ := bitOf q.nz
  have l := regionMark q (Oriented.outside (g:=g) (i:=i) (j:=j) ⟨s,b,z,y,u,n,f⟩ w)
  have c : awayAt i t := (restBit.mp (show (rest i (val g)).getLsbD t by rw [n];exact w)).1
  obtain ⟨m,_⟩ := sendsTo q w a d s z c e
  have nz := Lens.offStage d
  have v1 := (List.mem_filter.mp y).1
  obtain ⟨e1,e2⟩ := q.valid.closed _ s _ v1 (used y)
  have useJ : usedAt F j (val h) := by rcases e with h|h <;> rw [h] <;> assumption
  have clean : seeAt j (val h) = val h := by
    by_cases o : block i = block j
    · rcases sameBlock (List.mem_filter.mp z).1 v1 u o with ⟨hj,rfl⟩|⟨hi,rfl⟩
      · have x := q.narrow _ v1 trivial _ (tailVal (List.mem_map_of_mem a)) useJ nz
        rcases x with x|x
        · unfold Flow.rest at x;bv_decide
        have hi := (q.inside hj s z y).1
        have eq : Lens.window j = Lens.window (j-1) ||| stripe j := by
          have : j=1 ∨ j=4 := by simpa [dropHigh] using hj
          rcases this with rfl|rfl <;> decide
        unfold Flow.rest at n x;unfold seeAt at n f x ⊢;bv_decide
      have y1 := (q.inside hi s y z).2.2
      exact (q.nz (by rw [←n,Flow.rest,y1];simp)).elim
    have k := q.clean v1 (fun b => o (l.trans b.symm))
    exact withinBlock q.valid v1 k (tailVal (List.mem_map_of_mem a)) nz useJ
  have clean' := (placedView _ nz j).trans clean
  have ne : place F (val h) i ≠ place F (val h) j := by
    intro k
    rw [← k] at clean'
    exact visible clean' (occupied q w a d) m.2.2.1
  have z1 := charged v1 useJ nz
  refine ⟨a,d,m.2.1,z1,ne,?_⟩
  exact (q.orient a m.2.1 z1 ne).resolve_right
    (fun h => visible h.2 (occupied q w a d) m.2.2.1)

theorem sideValue (q : Exact F T r) (v : Oriented F T g i j)
    (e : x = g.1 ∨ x = g.2) (u : rest i x = 0) :
    (block i ≠ block j ∧ x ∈ stage F) ∨
    (dropHigh j ∧ i = j-1 ∧ x ∈ box (stage F) j F) := by
  obtain ⟨t,w⟩ := bitOf q.nz
  have l : block i = r := regionMark q (v.outside w)
  obtain ⟨m,_,y,z,n,f⟩ := v
  have a := (List.mem_filter.mp y).1
  have b := (List.mem_filter.mp z).1
  obtain ⟨i1,i2⟩ := q.valid.closed _ m _ a (used y)
  obtain ⟨j1,j2⟩ := q.valid.closed _ m _ b (used z)
  obtain ⟨p1,p2⟩ := parents q.valid m
  obtain ⟨n1,n2⟩ := nz q.valid.ok.1 q.valid.fr m
  have both : usedAt F i x ∧ usedAt F j x ∧ x ∈ wires F ∧ x ≠ 0 := by
    rcases e with rfl|rfl
    · exact ⟨i1,j1,p1,n1⟩
    exact ⟨i2,j2,p2,n2⟩
  obtain ⟨u1,u2,px,pn⟩ := both
  by_cases c : block i = block j
  · rcases sameBlock a b n c with ⟨d,rfl⟩|⟨d,rfl⟩
    · refine .inr ⟨d,rfl,?_⟩
      by_cases s : x ∈ stage F
      · exact (boxInfo _ _ _).1 s
      obtain ⟨h,ph,rfl,vh⟩ := source q.valid b u2 px s
      apply Classical.byContradiction;intro bad
      rw [place,if_neg (fun v => bad v.2)] at vh
      have ly := charged a u1 s
      rw [place,if_neg (fun v => (prevPlain d).1 v.1)] at ly
      have e := (q.inside d ph ly vh).2.1
      exact q.nz (e.symm.trans u)
    have h := (q.inside d m z y).2.2
    exact (q.nz (by rw [←f.1,Flow.rest,h];simp)).elim
  left;refine ⟨c,?_⟩
  apply Classical.byContradiction;intro s
  have t := (q.exterior a b l (fun v => c (l.trans v.symm)) px pn s u1 u2).1
  exact q.nz (t.symm.trans u)

end
end MC.Cut.Strip.Trail
