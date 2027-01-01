import RelayRun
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
variable {w : Nat} {X Y : Mask}
def Hidden (r t : Nat) := ∀ i ∈ positions, block i = r → ¬Portals.view i t

theorem Band.dist (b : Band F r t X) (p : Valid F) (l : Hidden r t) : District F r t :=
  ⟨p,b.pos,fun _ m => by rw [b.imports _ m];exact b.lane,l⟩

theorem known (p : Valid F) (s : i ∈ positions) (m : x ∈ wires F) (n : x ∉ stage F)
    (u : usedAt F i x) (a : seeAt i x ≠ x) : block i ∈ affected F := by
  exact List.mem_filter.mpr ⟨blockMem s,decide_eq_true (Classical.byContradiction
    (fun v => a (withinBlock p s v m n u)))⟩

theorem hasOther (s : i ∈ positions) (k : block i = r) (n : x ∉ stage F)
    (u : usedAt F i x) (a : Across F x) : bothSides F r x := by
  obtain ⟨j,b,l,c,v,w,e⟩ := a
  refine ⟨n,⟨_,s,k,u⟩,?_⟩
  by_cases z : block j = r
  · exact ⟨_,c,fun y => e (z.trans y.symm),w⟩
  exact ⟨_,b,z,v⟩

theorem endEdge (q : District F r t) (nf : ¬Forked F r)
    (a : ∀ i ∈ positions, block i = r → ∀ x ∈ wires F, x ∉ stage F → usedAt F i x →
      seeAt i (ρ x) = ρ (erase t x) ∧ (seeAt i (ρ x) = ρ x ↔ erase t x = x))
    (l : ∀ x ∈ targets F r t, ρ x ∈ top P)
    (m : g ∈ F) (n : val g ∉ stage F) (u : Active F ρ (val g) i) (k : block i = r)
    (d : x = g.1 ∨ x = g.2) (y : x ∉ stage F) (c : Across F x) (z : seeAt i (ρ x) ≠ ρ x) :
    seeAt i (ρ x) ∈ top P := by
  have p := q.ok
  obtain ⟨o,v⟩ := p.closed _ m _ u.1 u.2.1
  have usedX : usedAt F i x := by rcases d with rfl|rfl <;> assumption
  have mx : x ∈ wires F := by rcases d with rfl|rfl;exact (parents p m).1;exact (parents p m).2
  obtain ⟨h,mh,rfl⟩ := List.mem_map.mp ((List.mem_append.mp mx).resolve_right
    fun w => y ((stageInfo p.fr).1 w))
  have b := a _ u.1 k _ mx y usedX
  rw [b.1]
  apply l
  apply q.last nf mh ⟨hasOther u.1 k y usedX c,mt b.2.mpr z⟩ m (charged u.1 u.2.1 n)
    ((blockPlace _ _ _).trans k) d
  rintro ⟨⟨_,_,j,s1,ne,w⟩,diff⟩
  exact diff ((a _ u.1 k _ (tailVal (List.mem_map_of_mem m)) n u.2.1).2.mp
    (u.2.2 ⟨i,u.1,j,s1,u.2.1,w,fun h => ne (h.symm.trans k)⟩))

theorem normal (q : District F r t) (s : i ∈ positions) (k : block i = r)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) :
    seeAt i (id x) = id (erase t x) ∧ (seeAt i (id x) = id x ↔ erase t x = x) := by
  simp [q.mask s k m n u]

theorem insidePair (p : Valid F) (h : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : District F r t) (c : District F s w) : Aligned F id := by
  intro x m n i a j d u v e
  simp only [id]
  by_cases l : block i ∈ affected F
  · rcases h _ l with k|k
    · rw [b.mask a k m n u,b.mask d (e.symm.trans k) m n v]
    rw [c.mask a k m n u,c.mask d (e.symm.trans k) m n v]
  have f : seeAt i x = x := Classical.byContradiction (fun z => l (known p a m n u z))
  have g : seeAt j x = x := Classical.byContradiction (fun z => l (e.symm ▸ known p d m n v z))
  exact f.trans g.symm

theorem outsidePair (p : Valid F) (h : ∀ i ∈ affected F, i = r ∨ i = s)
    (b : District F r t) (c : District F s w) (f : ¬Forked F r) (j : ¬Forked F s)
    (l : targets F r t ⊆ top P) (k : targets F s w ⊆ top P) : Border F id P := by
  intro g m n i u x d y a z
  obtain ⟨o,v⟩ := p.closed _ m _ u.1 u.2.1
  have usedX : usedAt F i x := by rcases d with rfl|rfl <;> assumption
  have mx : x ∈ wires F := by rcases d with rfl|rfl;exact (parents p m).1;exact (parents p m).2
  rcases h _ (known p u.1 mx y usedX z) with e|e
  · exact endEdge (ρ:=id) b f (fun _ s k _ => normal b s k) (fun _ w => l w) m n u e d y a z
  exact endEdge (ρ:=id) c j (fun _ s k _ => normal c s k) (fun _ w => k w) m n u e d y a z

end
end MC.Cut.Strip.Fold
