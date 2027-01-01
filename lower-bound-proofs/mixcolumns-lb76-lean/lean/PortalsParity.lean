import PortalsPrice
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

variable {z : Mask}

def coordinate (t : Nat) : TestBit := fun x => x.getLsbD t

theorem readBit (t : Nat) : Linear (coordinate t) :=
  ⟨by simp [coordinate],fun x y => by simp [coordinate,BitVec.getLsbD_xor]⟩

theorem Linear.plus (l : Linear f) (k : Linear b) : Linear (Echo.plus f b) := by
  refine ⟨by rw [Echo.plus,l.zero,k.zero];rfl,?_⟩
  intro x y
  simp only [Echo.plus,l.add,k.add]
  bv_decide

theorem apart (a : x ≠ 0) (n : x ≠ y) :
    ∃ f : TestBit, Linear f ∧ f x ∧ f y = false := by
  obtain ⟨i,v⟩ := bitOf a
  by_cases w : y.getLsbD i
  · have e : x ^^^ y ≠ 0 := by bv_decide
    obtain ⟨j,s⟩ := bitOf e
    rw [BitVec.getLsbD_xor] at s
    by_cases z : y.getLsbD j
    · exact ⟨_,(readBit i).plus (readBit j),by simp [Echo.plus,coordinate,v,z] at *;assumption,
        by simp [Echo.plus,coordinate,w,z]⟩
    exact ⟨_,readBit j,by simpa [z] using s,Bool.eq_false_iff.mpr z⟩
  exact ⟨_,readBit i,v,Bool.eq_false_iff.mpr w⟩

theorem outsideSpan (a : x ≠ 0) (u : x ≠ y) (v : x ≠ z) (w : x ≠ y ^^^ z) :
    ∃ f : TestBit, Linear f ∧ f x ∧ f y = false ∧ f z = false := by
  obtain ⟨f,l,p,q⟩ := apart a u
  by_cases t : f z
  · obtain ⟨b,k,e,h⟩ := apart (x:=x ^^^ z) (y:=y) (by bv_decide) (by bv_decide)
    rw [k.add] at e
    by_cases m : b x
    · exact ⟨b,k,m,h,by simpa [m] using e⟩
    have c : b z := by simpa [m] using e
    exact ⟨_,l.plus k,by simp [Echo.plus,p,m],by simp [Echo.plus,q,h],by simp [Echo.plus,t,c]⟩
  exact ⟨f,l,p,q,Bool.eq_false_iff.mpr t⟩

theorem isolated (p : Valid F) (l : Linear f) (e : a ∈ arrivals F r) (y : f (signal F a))
    (o : ∀ k ∈ arrivals F r, f (signal F k) → k = a) : Isolates F r := by
  obtain ⟨m,u,w,_⟩ := arrival.mp e
  refine ⟨f,a.1,a.2,p,l,m,u,w,y,?_⟩
  intro j h b v z t
  exact o (j,h) (arrival.mpr ⟨b,v,z,fun n => by
    change Flow.incoming F j h = 0 at n;rw [n,l.zero] at t;contradiction⟩) t

theorem forced (p : Valid F) (n : ¬Isolates F r) (m : a ∈ arrivals F r)
    (s : ∀ k ∈ arrivals F r, k = a ∨ k = b' ∨ k = d) :
    signal F a = signal F b' ∨ signal F a = signal F d ∨
      signal F a = signal F b' ^^^ signal F d := by
  apply Classical.byContradiction;intro e
  obtain ⟨f,l,x,y,z⟩ := outsideSpan (show signal F a ≠ 0 from (arrival.mp m).2.2.2)
    (y:=signal F b') (z:=signal F d) (fun h => e (.inl h)) (fun h => e (.inr (.inl h)))
    (fun h => e (.inr (.inr h)))
  apply n;apply isolated p l m x
  intro k v b
  rcases s k v with h|rfl|rfl
  · exact h
  · rw [y] at b;contradiction
  · rw [z] at b;contradiction

theorem tripleLaw (p : Valid F) (n : ¬Isolates F r) (e : arrivals F r = [a,b',d]) :
    (signal F a = signal F b' ∧ signal F a = signal F d) ∨
      signal F a ^^^ signal F b' ^^^ signal F d = 0 := by
  have x := forced (a:=a) (b':=b') (d:=d) p n (by simp [e]) (by simp [e])
  have y := forced (a:=b') (b':=a) (d:=d) p n (by simp [e]) (by simp [e])
  have z := forced (a:=d) (b':=a) (d:=b') p n (by simp [e]) (by simp [e])
  bv_decide

end
end MC.Cut.Strip.Portals
