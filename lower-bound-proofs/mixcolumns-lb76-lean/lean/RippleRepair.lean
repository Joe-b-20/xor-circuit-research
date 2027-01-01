import RippleEnvelope
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}

theorem mixed78 {j : Nat} (p : Valid F) (f : affected F = [r])
    (c : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d) (n : signal F a ∉ stage F)
    (k : ¬Basic F d) (h : j ∈ blocks) (cl : Cluster F r j) : 78 ≤ F.length := by
  have m := (c a).mpr (.inl rfl);have u := (c d).mpr (.inr rfl)
  have v : signal F d ∈ stage F := Classical.byContradiction fun z => k (basicOf p u z)
  obtain ⟨ρ,e⟩ := editExists p
  obtain ⟨P,b,w,t⟩ := e.allocation p
  obtain ⟨Q,y,l,rc,z⟩ := loan p f b m n
  have s0 := threeGone p e c n k
  obtain ⟨s,s1,s2,s3⟩ := partLane p f m n
  obtain ⟨q,q1,q2,q3⟩ := atLane p u v
  have g (x) (o : x ∈ arrivals F r) (b)
      (r1 : ∀ i ∈ positions, receives F x i → Portals.view i b)
      (i) (s : i ∈ positions) (l : ¬Harbor.possible r j b i) : correction F x i = 0 := by
    apply if_neg;intro e;apply l
    refine Bool.and_eq_true_iff.mpr ⟨Bool.or_eq_true_iff.mpr ?_,r1 _ s e⟩
    by_cases w : block i = r
    · exact .inl (beq_iff_eq.mpr w)
    exact .inr (beq_iff_eq.mpr (cl x o i ⟨s,w,e.1⟩))
  have limit := clusterTable _ (List.mem_filter.mp (arrival.mp m).2.1).1
    _ (List.mem_filter.mp (arrival.mp u).2.1).1
    ((arrival.mp m).2.2.1.trans (arrival.mp u).2.2.1.symm) _ h _ s1 s2 _ q1 q2
  rw [(arrival.mp m).2.2.1] at limit
  let pay := fun i => fee2 (Harbor.possible r j s i) (Harbor.possible r j q i)
  have b1 : (positions.map pay).sum ≤ 12 := limit
  have fix (i) (s' : i ∈ positions) : Makes (Bundle.stock Q i) i (pay i) := by
    have supply := (b.stock w i s').trans (l.store i)
    refine patchPlane s' (fun _ m => supply (haveOutput p ρ s' m))
      (fun _ m => correct2 p f e c s' m) ?_ ?_ (g _ m _ s3 i s') (g _ u _ q3 i s')
    · unfold correction;split
      next a1 =>
        by_cases d : block i = r
        · exact supply (onShelf _ _ _ (.inr (inside p m n s' d a1).2.2))
        have y : Hit F r a i := ⟨s',d,a1.1⟩
        rw [externalFull p f m n y];exact z _ y
      exact here Q i List.mem_cons_self
    unfold correction;split
    · exact supply (onShelf _ _ _ (baseMem p s' v))
    exact here Q i List.mem_cons_self
  have := y.finishOn (S:=Bundle.stock Q) (B:=pay) (fun _ _ => List.Subset.refl _) fix
  omega

theorem pairFloor (p : Valid F) (f : affected F = [r]) (e : arrivals F r = [a,d]) :
    78 ≤ F.length ∨ 93 ≤ routedCost F := by
  by_cases h : 93 ≤ routedCost F
  · exact .inr h
  left
  by_cases o : signal F a = signal F d
  · obtain ⟨_,_,_,w⟩ := Portals.common p f (by simp [e,o]);exact w.floor.1
  have n (x : Basic F a) (y : Basic F d) : False := h (pair93 p e x y o)
  rcases pairUsed p f e with ⟨j,l,k⟩|⟨i,j,v,w,y⟩
  · have ma : a ∈ arrivals F r := by simp [e]
    have md : d ∈ arrivals F r := by simp [e]
    by_cases z : signal F a ∈ stage F
    · by_cases t : signal F d ∈ stage F
      · exact clustered p f e z t (Harbor.distinct p ma md z t o) l k
      exact mixed78 p f (a:=d) (d:=a) (by simp [e,or_comm]) t
        (fun x => n x (basicOf p md t)) l k
    exact mixed78 p f (a:=a) (d:=d) (by simp [e]) z (n (basicOf p ma z)) l k
  obtain ⟨x,z⟩ := dedicatedBoth p f e v w y
  exact (n x z).elim

end
end MC.Cut.Strip.Ripple
