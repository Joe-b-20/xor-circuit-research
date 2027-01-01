import PortalsUniform
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}

theorem fromEntry (p : Valid F) (v : a ∈ entries F r t) :
    a ∈ arrivals F r ∧ (signal F a).getLsbD t := by
  obtain ⟨b,e⟩ := entryMem.mp v
  have z := (portBit p e.1 e.2.1).mpr e
  exact ⟨arrival.mpr ⟨e.1,e.2.1,b,by intro y;rw [y] at z;simp at z⟩,z⟩

theorem intoEntry (p : Valid F) (e : a ∈ arrivals F r) (z : (signal F a).getLsbD t) :
    a ∈ entries F r t := by
  obtain ⟨m,u,y,_⟩ := arrival.mp e
  exact entryMem.mpr ⟨y,(portBit p m u).mp z⟩

theorem sole (p : Valid F) (v : routedCost F ≤ 91) (n : (entries F r t).length = 1) :
    arrivals F r ⊆ entries F r t := by
  obtain ⟨c,q,w,y,_⟩ := oneFork p n
  intro a m
  apply intoEntry p m
  rw [←y];exact forkUniform q v w m

theorem sharedBit (p : Valid F) (v : routedCost F ≤ 91)
    (l : ∀ k ∈ arrivals F r, k = a ∨ k = b') (m : a ∈ arrivals F r) (n : b' ∈ arrivals F r)
    (e : (signal F a).getLsbD t) : (signal F b').getLsbD t := by
  apply Classical.byContradiction;intro f
  have c : entries F r t ⊆ [a] := by
    intro k x
    obtain ⟨s,h⟩ := fromEntry p x
    refine List.mem_singleton.mpr ((l _ s).resolve_right ?_)
    rintro rfl;contradiction
  have le : (entries F r t).length ≤ [a].length := subLen (((slotsDistinct p).filter _).filter _) c
  have ge := subLen (show [a].Nodup by simp)
    (show [a] ⊆ entries F r t by simp [intoEntry p m e])
  simp only [List.length_cons,List.length_nil] at le ge
  exact f (fromEntry p (sole p v (r:=r) (t:=t) (by omega) n)).2

theorem pairLaw (p : Valid F) (v : routedCost F ≤ 91) (e : arrivals F r = [a,b']) :
    signal F a = signal F b' := by
  apply BitVec.eq_of_getLsbD_eq;intro t _
  apply Bool.eq_iff_iff.mpr
  exact ⟨sharedBit p v (r:=r) (by simp [e]) (by simp [e]) (by simp [e]),
    sharedBit p v (r:=r) (by simp [e,or_comm]) (by simp [e]) (by simp [e])⟩

theorem branchAll (p : Valid F) (v : routedCost F ≤ 91) (f : Branches F r t)
    (m : a ∈ arrivals F r) : (signal F a).getLsbD t := by
  obtain ⟨h,_,e⟩ := f
  obtain ⟨c,q,w,y,_⟩ := firstFork p (i:=h.1) (g:=h.2) e
  rw [←y];exact forkUniform q v w m

theorem triangleNoFork (p : Valid F) (v : routedCost F ≤ 91) (e : arrivals F r = [a,b',d])
    (x : signal F a ^^^ signal F b' ^^^ signal F d = 0) : ¬Forked F r := by
  rintro ⟨t,k,y,w⟩
  have h := fun a m => branchAll p v (t:=t) (r:=r) ⟨k,y,w⟩ (a:=a) m
  have z := congrArg (fun x : Mask => x.getLsbD t) x
  simp [h a (by simp [e]),h b' (by simp [e]),h d (by simp [e])] at z

end
end MC.Cut.Strip.Portals
