import SpanHeavy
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

open Classical Bridge
variable {w : Nat} {X Y : Mask}
namespace SpanX
theorem Two.spendHeavy {c : Nat} (z : Two F X Y) (e : Edit F ρ)
    (w : ticket (book F 7) (nib 7 X) (nib 7 Y) c) :
    89 + savings F ρ ≤ F.length + damages ρ 1 + 12 := by
  obtain ⟨a,b,t,P,d,ins,wxy,cost⟩ := z.install 0 w.1
  have tail (x) (m : x ∈ primary (col 7)) : tailMap X Y c (Harbor.diff ρ x) = 0 := by
    rw [if_pos rfl] at t
    · exact erasePlane t.1 t.2 (z.flat.errors z.good e (foreignInfo z.good z.a).1
        (foreignInfo z.good z.b).1 (by decide : 7 ∈ positions) m)
  obtain ⟨Q,g,inc,r,v⟩ := (dispatchScheme z e c).allocateMore z.good e d ins
  let B := fun i => damages (goal X Y c ρ i) i
  have jobs (i) (s : i ∈ positions) : Makes (Bundle.stock Q i) i (B i) := by
    have out (x) (m : x ∈ primary (col i)) : goal X Y c ρ i x ∈ Bundle.stock Q i := by
      rw [←(z.recover e a b tail s m).1]
      exact (r x (z.good.ok.2 _ ((Zones.zoneSeeds _ s).2.2 m)) _ s (selected m)).localAt _ s (selected m)
    have key (x) (m : x ∈ wrong (goal X Y c ρ i) i) :
        Harbor.diff (goal X Y c ρ i) x ∈ ([] : List Gate).map val ++ Bundle.stock Q i := by
      apply Harbor.here Q i
      rcases (z.recover e a b tail s (List.mem_filter.mp m).1).2 with h|h|h|h <;> rw [h]
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (g.cover (foreignInfo z.good z.a).1)
      · exact List.mem_cons_of_mem _ (g.cover (foreignInfo z.good z.b).1)
      exact inc wxy
    simpa [B] using (byKeys (G:=[]) out True.intro key)
  have h := finish89 (S:=Bundle.stock Q) (B:=B) g (expensiveOf z w ins wxy g inc) (fun _ _ => List.Subset.refl _) jobs
  have y (i) := unaffected (j:=i) z.good z.only e
  have x0 := y 0 (by decide) (by decide) (by decide) (by decide)
  have x2 := y 2 (by decide) (by decide) (by decide) (by decide)
  have x5 := y 5 (by decide) (by decide) (by decide) (by decide)
  have x6 := y 6 (by decide) (by decide) (by decide) (by decide)
  change 89 ≤ Bundle.totalCost Q + (damages ρ 0 + (damages ρ 1 + (damages ρ 2 +
    (damages (mid X Y c) 3 + (damages (mid X Y c) 4 + (damages ρ 5 + (damages ρ 6 +
    (damages (tailMap X Y c) 7 + 0)))))))) at h
  omega

theorem impossible (l : F.length ≤ 76) (e : Edit F ρ) (v : Narrow F ρ X Y) : False := by
  obtain ⟨z,k,_,a,b,_⟩ := v
  obtain ⟨c,y⟩ := sell k
  have := z.spendHeavy e y
  omega

/-- No restriction on the routed cost, the number of affected blocks,
the multiplicity of any import, or the fork structure. -/
theorem plane77 (z : Two F X Y) : 77 ≤ F.length := by
  apply Nat.le_of_not_gt;intro n
  obtain ⟨ρ,e⟩ := editExists z.good
  rcases fourCases z (by omega) e with q|q <;> exact impossible (by omega) e q

theorem rankThree (p : Valid F) (l : F.length ≤ 76) (h : Seven F) : Independent3 F := by
  rcases (allCapacity p h l).2.2.2 with y|⟨_,_,z⟩
  · exact y
  have := plane77 z;omega

theorem dichotomy (p : Valid F) (l : F.length ≤ 76) :
    Independent3 F ∨ ∃ X Y w, Cross F X Y w := by
  rcases ranks p (by omega) with h|⟨X,Y,w,a,b,d,u,s,v,k,m,y,_⟩
  · exact .inl h
  by_cases n : w = 7
  · subst w
    have := plane77 (show Two F X Y from ⟨p,a,b,d,u,v,k⟩);omega
  obtain ⟨e,f⟩ := y n
  exact .inr ⟨X,Y,w,a,b,d,u,s,n,v,k,f (by omega),m,by have := priceUpper 7 (nib 7 X);omega⟩
end SpanX

end
end MC.Cut.Strip.Fold
