import FoldSquash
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
variable {X Y Z : Mask} {o b' : Spot}

theorem targetsEight : (positions.map (fun i => ((primary (col i)).filter
    (fun x => nib 2 x != 0)).length)).sum = 8 := by native_decide

open Classical
theorem smallDamage (f v : Nib) : Ripple.changed (squash f v) ≤ 8 := by
  apply Nat.le_trans _ (Nat.le_of_eq targetsEight)
  apply sumBound
  intro i y
  apply subLen ((Ripple.outputFacts y).1.filter _)
  intro x m
  obtain ⟨a,h⟩ := List.mem_filter.mp m
  refine List.mem_filter.mpr ⟨a,bne_iff_ne.mpr ?_⟩
  intro z
  have k : x &&& stripe 2 = 0 := by simpa using MC.Cut.extract 2 (by decide) x 0 (z.trans (nib0 _).symm)
  apply bne_iff_ne.mp h
  change squash f v x = x
  unfold squash;rw [z,if_neg (by simp [dot])];unfold erase;bv_decide

theorem rankThree (p : Valid F) (h : affected F = [r])
    (c : arrivals F r = [a,d,o,b']) (l : ∀ k ∈ arrivals F r, signal F k ∈ stage F)
    (t : Ripple.InStripe F r 2)
    (nd : [signal F a,signal F d,signal F o,signal F b'].Nodup)
    (y : signal F a ^^^ signal F d ^^^ signal F o ^^^ signal F b' = 0) : 81 ≤ F.length := by
  have ma : a ∈ arrivals F r := by simp [c]
  have md : d ∈ arrivals F r := by simp [c]
  have mo : o ∈ arrivals F r := by simp [c]
  have mb : b' ∈ arrivals F r := by simp [c]
  have n (k) (m : k ∈ arrivals F r) : signal F k ≠ 0 := (arrival.mp m).2.2.2
  have q : signal F a ^^^ signal F d ^^^ signal F o = signal F b' := by bv_decide
  simp at nd
  obtain ⟨f,v,b,⟨j1,j2,j3⟩,diffs⟩ := squashChoice (t _ ma) (t _ md) (t _ mo)
    (n _ ma) (n _ md) (n _ mo) (by grind) (by grind) (by grind) (by rw [q];exact n _ mb)
  have kill (i) (k) (m : k ∈ arrivals F i) : squash f v (signal F k) = 0 := by
    have z := affectedOf p m;rw [h,List.mem_singleton] at z;subst i
    simp only [c,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · exact j1
    · exact j2
    · exact j3
    rw [←q,squashAdd,squashAdd,j1,j2,j3];simp
  have nd1 : ((arrivals F r).map Prod.snd).Nodup := injMapND ((slotsDistinct p).filter _)
    (fun _ y _ w z => Ripple.noDuplicate p (by decide) t y w z)
  have sub : (arrivals F r).map Prod.snd ⊆ F.filter (freeMap F (squash f v)) := by
    intro g m
    obtain ⟨k,u,rfl⟩ := List.mem_map.mp m
    refine List.mem_filter.mpr ⟨(arrival.mp u).1,decide_eq_true ⟨nonstage (arrival.mp u).2.1,?_⟩⟩
    have z := kill r k u
    rcases singleRaw p u (l _ u) with ⟨a1,a2⟩|⟨a1,a2⟩
    · exact .inr (.inl (by simpa [Portals.signal,Flow.incoming,a1,a2] using z))
    exact .inl (by simpa [Portals.signal,Flow.incoming,a1,a2] using z)
  have save := subLen nd1 sub
  rw [List.length_map,c] at save
  change 4 ≤ (F.filter (freeMap F (squash f v))).length at save
  obtain ⟨R,U,V⟩ := beginBuild p
  obtain ⟨P,B,_,w,g⟩ := linearRun p (squashAdd f v) (fun _ => squashFits p kill)
    U (squashStage p U b) p.ok.1 (List.Subset.refl _)
  change Bundle.totalCost P + _ + kept F ≤ _ at g
  obtain ⟨Q,K,E,bill,supply⟩ := Ripple.coverSpace B (by decide : 2 ∈ positions)
    (l _ ma) (l _ md) (l _ mo) (t _ ma) (t _ md) (t _ mo) (by rw [q];exact l _ mb)
  have patch (i) (d : i ∈ positions) : Makes (Bundle.stock Q i) i (damages (squash f v) i) := by
    have A := (B.stock w i d).trans (E.store i)
    have out (x) (m : x ∈ primary (col i)) := A (haveOutput p (squash f v) d m)
    have keys (x) (_ : x ∈ wrong (squash f v) i) : Harbor.diff (squash f v) x ∈ Bundle.stock Q i :=
      Harbor.here _ _ (supply _ (diffs x))
    simpa using byKeys (G:=[]) out True.intro keys
  have k := K.finishOn (S:=Bundle.stock Q) (B:=damages (squash f v))
    (fun _ _ => List.Subset.refl _) patch
  have h1 := smallDamage f v
  unfold Ripple.changed at h1
  have B1 (x y) : Ripple.missing F x y ≤ 1 := by unfold Ripple.missing;split <;> omega
  have h2 := B1 (signal F a) (signal F d)
  have h3 := B1 (signal F a) (signal F o)
  have h4 := B1 (signal F d) (signal F o)
  omega

theorem excludeOne (p : Valid F) (l : F.length ≤ 77) : ¬Ripple.Focus92 F := by
  rintro ⟨r,h,_,⟨_,u⟩|⟨a,d,o,b',c,m,y,z⟩⟩
  · exact noTriangle p h l u
  rcases z.resolve_right (noPairs p h l c m) with ⟨_,s,_,b,_⟩
  have := rankThree p h c m s b.1 y;omega

theorem final92 (p : Valid F) (l : F.length ≤ 77) (v : routedCost F ≤ 92) :
    routedCost F = 92 ∧ SevenSplit F := by
  obtain ⟨c,z⟩ := focus92 p l v
  exact ⟨c,z.resolve_right (excludeOne p l)⟩

end
end MC.Cut.Strip.Fold
