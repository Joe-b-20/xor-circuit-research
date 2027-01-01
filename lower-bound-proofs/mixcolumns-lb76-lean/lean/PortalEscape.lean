import Complete94
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- A marked wire erased by ρ cannot be consumed solely by readers of
erased stage signals on which its marked coordinate vanishes. -/
theorem escape {L : List Gate} (p : Valid F) (lin : Lin ρ) (m : Mark F b a)
    (n : ρ (val a.2) = 0)
    (read : ∀ g ∈ L, ∃ y ∈ stage F, readsMask g y ∧ ρ y = 0 ∧ y.getLsbD b = false) :
    ∃ k ∈ F.filter (freeMap F ρ), k ∉ L := by
  let T := fun g => ∃ i, Mark F b (i,g) ∧ ρ (val g) = 0
  obtain ⟨S,h,G,eq,⟨j,mark,kill⟩,last⟩ :=
    firstIn T F.reverse ⟨a.2,List.mem_reverse.mpr m.1,a.1,m,n⟩
  have ord : F = G.reverse ++ h::S.reverse := by
    have := congrArg List.reverse eq;simpa using this
  obtain ⟨c,child⟩ := successor p mark
  obtain ⟨cg,cu,cw,ch,_⟩ := child
  have cm : c.2 ∈ G := List.mem_reverse.mp (laterChild p ord cg ch)
  refine ⟨c.2,List.mem_filter.mpr ⟨cg,decide_eq_true ⟨nonstage cu,?_⟩⟩,?_⟩
  · rcases ch with v|v
    · exact .inl (v ▸ kill)
    exact .inr (.inl (v ▸ kill))
  intro use
  obtain ⟨y,sy,rd,ky,b0⟩ := read _ use
  have ne : val h ≠ y := fun t => nonstage mark.2.1 (t.symm ▸ sy)
  have sum : val c.2 = val h ^^^ y := by
    change val h = c.2.1 ∨ val h = c.2.2 at ch
    unfold readsMask at rd
    change c.2.1 ^^^ c.2.2 = val h ^^^ y;bv_decide
  refine last _ cm ⟨c.1,⟨cg,cu,cw,?_⟩,?_⟩
  · change (val c.2).getLsbD b
    rw [sum,BitVec.getLsbD_xor,b0];simpa using mark.2.2.2
  rw [sum,lin.linear,ky,kill];rfl

theorem readerAt (p : Valid F) (m : a ∈ arrivals F s) (st : signal F a ∈ stage F) :
    NextReader F (signal F a) a.2 := by
  obtain ⟨mg,u,_,nz⟩ := arrival.mp m
  have h := (List.mem_filter.mp u).1
  have read : readsMask a.2 (signal F a) := by
    unfold Portals.signal Flow.incoming readsMask
    rcases rawCases p h a.2.1 with e|⟨_,e⟩ <;> rcases rawCases p h a.2.2 with f|⟨_,f⟩
    · unfold Flow.incoming at nz;bv_decide
    · bv_decide
    · bv_decide
    apply (nonstage u _).elim
    rw [Portals.signal,Flow.incoming,e,f] at st;exact st
  refine ⟨mg,nonstage u,read,?_⟩
  intro Y v d j
  have h := RankEdit.Pair.present p v
  have sta : a.2.1 ∈ stage F ∧ a.2.2 ∈ stage F := by
    rcases read with a|a <;> rcases j with e|e
    · exact (d (e.symm.trans a)).elim
    · exact ⟨a.symm ▸ st,e.symm ▸ h⟩
    · exact ⟨e.symm ▸ h,a.symm ▸ st⟩
    · exact (d (e.symm.trans a)).elim
  apply ReaderCount.goesOn p u
  unfold Flow.incoming rawIn at nz
  rw [if_pos sta.1,if_pos sta.2] at nz
  rwa [val,restXor]

theorem otherSide (p : Valid F) (bx : Fold.Band F r t X) (su : u ∈ positions) (ne : t ≠ u)
    (lin : Lin ρ) (kill : ρ X = 0) (lane : Ripple.InStripe F s u)
    (st : ∀ a ∈ arrivals F s, signal F a ∈ stage F)
    (zero : ∀ a ∈ arrivals F s, ρ (signal F a) = 0) :
    (arrivals F s).length + 1 ≤ (F.filter (freeMap F ρ)).length := by
  let L := (arrivals F s).map Prod.snd
  have nd : L.Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ h _ n y => Ripple.noDuplicate p su lane h n y)
  have sub : L ⊆ F.filter (freeMap F ρ) := by
    intro g m;obtain ⟨d,h,rfl⟩ := List.mem_map.mp m
    exact ReaderCount.member (readerAt p h (st _ h)) (zero _ h)
  obtain ⟨a,h⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by rw [bx.count];decide)
  have reader := ReaderCount.reader p bx h
  suffices ∃ k ∈ F.filter (freeMap F ρ), k ∉ L by
    obtain ⟨k,m,n⟩ := this
    have z := subLen (List.nodup_cons.mpr ⟨n,nd⟩) (List.cons_subset.mpr ⟨m,sub⟩)
    simpa [L] using z
  by_cases o : a.2 ∈ L
  · obtain ⟨b,hb⟩ := bitOf bx.ne
    have bit (g) (m : g ∈ L) : ∃ y ∈ stage F, readsMask g y ∧ ρ y = 0 ∧ y.getLsbD b = false := by
      obtain ⟨d,v,rfl⟩ := List.mem_map.mp m
      refine ⟨_,st _ v,(readerAt p v (st _ v)).2.2.1,zero _ v,?_⟩
      have l := lane d v
      have q := stripeApart bx.pos su ne
      have hx := bx.lane
      have k : X &&& signal F d = 0 := by unfold localTo at l hx;bv_decide
      have r := congrArg (fun x : Mask => x.getLsbD b) k
      simpa [hb] using r
    obtain ⟨y,sy,m,k,v⟩ := bit _ o
    have neq : X ≠ y := by intro r;rw [←r,hb] at v;contradiction
    have sum : val a.2 = X ^^^ y := by
      have u := reader.2.2.1;unfold readsMask at m u
      unfold val;bv_decide
    have mark : Mark F b a := by
      obtain ⟨mem,use,_,_⟩ := arrival.mp h
      have x : (Flow.incoming F a.1 a.2).getLsbD b := by
        change (signal F a).getLsbD b;rw [bx.imports _ h];exact hb
      refine ⟨mem,use,((portBit p mem use).mp x).2.2.1,?_⟩
      simp [sum,hb,v]
    exact escape p lin mark (by rw [sum,lin.linear,kill,k];rfl) bit
  exact ⟨_,ReaderCount.member reader kill,o⟩
end
end MC.Cut.Strip.Fold.Triad.PortalFour
