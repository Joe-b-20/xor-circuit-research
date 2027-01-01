import FoldGlobal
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

theorem Global.covers (q : Global F 7 T) (l : F.length ≤ 77)
    (a : 2 ≤ (arrivals F r).length) (m : g ∈ F.filter (spare F 8 T)) :
    ∃ i, (i,g) ∈ arrivals F r := by
  have v : Ripple.InStripe F r 7 := fun a m => by rw [q.imports r _ m];exact q.lane
  have nd : ((arrivals F r).map Prod.snd).Nodup := injMapND ((slotsDistinct q.good).filter _)
    (fun _ h _ n y => Ripple.noDuplicate q.good q.pos v h n y)
  have h : (arrivals F r).map Prod.snd ⊆ F.filter (spare F 8 T) := by
    intro g b;obtain ⟨x,o,rfl⟩ := List.mem_map.mp b;exact q.incoming o
  have e : g ∈ (arrivals F r).map Prod.snd := by
    apply Classical.byContradiction;intro z
    have w := subLen (List.nodup_cons.mpr ⟨z,nd⟩) (List.cons_subset.mpr ⟨m,h⟩)
    rw [List.length_cons,List.length_map] at w
    have y := q.price;rw [if_pos rfl] at y;omega
  obtain ⟨⟨i,b⟩,w,rfl⟩ := List.mem_map.mp e
  exact ⟨i,w⟩

theorem geometry7 : ∀ i ∈ positions, ∀ k ∈ positions, ∀ j ∈ positions,
    block i ≠ block k → ¬Portals.view i 7 → ¬Portals.view k 7 → Portals.view j 7 →
      Lens.window i &&& Lens.window k &&& Lens.window j = 0 := by native_decide

theorem Global.blind {k : Nat} (q : Global F 7 T) (z : r ≠ s)
    (a : (i,g) ∈ arrivals F r) (b : (k,g) ∈ arrivals F s)
    (p : j ∈ positions) (u : usedAt F j (val g)) : seeAt j T = 0 := by
  obtain ⟨m,v,y,_⟩ := arrival.mp a
  obtain ⟨_,w,d,_⟩ := arrival.mp b
  have e : seeAt i T = 0 := by rw [←q.imports _ _ a];exact hidden q.good a
  have f : seeAt k T = 0 := by rw [←q.imports _ _ b];exact hidden q.good b
  have I : i ∈ positions := (List.mem_filter.mp v).1
  have K : k ∈ positions := (List.mem_filter.mp w).1
  have h : ¬Portals.view i 7 := fun c => q.ne (((viewLaw I q.pos q.lane).trans (if_pos c)).symm.trans e)
  have l : ¬Portals.view k 7 := fun c => q.ne (((viewLaw K q.pos q.lane).trans (if_pos c)).symm.trans f)
  apply Classical.byContradiction;intro t
  have V : Portals.view j 7 := by
    apply Classical.byContradiction;intro o
    exact t ((viewLaw p q.pos q.lane).trans (if_neg o))
  have X := geometry7 i I k K j p (by rw [show block i = r from y,show block k = s from d];exact z) h l V
  have M : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have N : val g ∉ stage F := nonstage v
  have A := q.part I M N (used v)
  have B := q.part K M N (used w)
  have C := q.light p M N u t
  have H : val g = 0 ∨ val g = T := by
    unfold EitherZero Flow.rest at A B
    unfold seeAt at A B C e f
    bv_decide
  rcases H with aa|aa
  · exact Flow.nonzero q.good v aa
  exact N (aa.symm ▸ q.st)

theorem Global.undamaged (q : Global F 7 T) (l : F.length ≤ 77)
    (z : r ≠ s) (a : 2 ≤ (arrivals F r).length) (b : 2 ≤ (arrivals F s).length)
    (p : j ∈ positions) (m : g ∈ F) (n : val g ∉ stage F)
    (u : usedAt F j (val g)) : seeAt j (Harbor.leak F g) = 0 := by
  have one (x : Mask) (arm : x = g.1 ∨ x = g.2) : seeAt j (Harbor.lost F g x) = 0 := by
    unfold Harbor.lost;split
    · rename_i o
      obtain ⟨i,d,y,h⟩ := originArm q.good m n arm o
      have e := q.imports _ _ d
      have c := singleRaw q.good d (by rw [e];exact q.st)
      change Flow.incoming F i g = T at e
      unfold Flow.incoming at e
      change (rawIn F i g.1 = 0 ∧ rawIn F i g.2 = g.2) ∨
        (rawIn F i g.2 = 0 ∧ rawIn F i g.1 = g.1) at c
      have eq : x = T := by rcases arm with rfl|rfl <;> bv_decide
      obtain ⟨i₁,o₁⟩ := q.covers l a (q.incoming d)
      obtain ⟨i₂,o₂⟩ := q.covers l b (q.incoming d)
      rw [eq];exact q.blind z o₁ o₂ p u
    simp [seeAt]
  have A := one g.1 (.inl rfl)
  have B := one g.2 (.inr rfl)
  unfold Harbor.leak
  unfold seeAt at A B ⊢;bv_decide

theorem Global.twoBlocks (q : Global F t T)
    (z : r ≠ s) (a : 2 ≤ (arrivals F r).length) (b : 2 ≤ (arrivals F s).length) :
    78 ≤ F.length := by
  apply Nat.le_of_not_gt;intro k
  have l : F.length ≤ 77 := by omega
  by_cases h : t = 7
  · subst t
    obtain ⟨ρ,e⟩ := editExists q.good
    have patch : ∀ j ∈ positions, Patch F ρ j 0 := by
      intro j p
      refine ⟨[],True.intro,Nat.le_refl 0,?_⟩
      intro x m
      have w := e.outputSpan q.good p (D:=fun y => y=0) ⟨rfl,by rintro _ _ rfl rfl;simp⟩
        (fun _ => q.undamaged l z a b p) m
      have eq : ρ x = x := by change Harbor.diff ρ x = 0 at w;unfold Harbor.diff at w;bv_decide
      have u := haveOutput q.good ρ p m
      rw [eq] at u;exact u
    have y := e.price q.good (B:=fun _ => 0) patch
    have w : (positions.map (fun _ => 0 : Nat → Nat)).sum = 0 := by decide
    omega
  have y := q.lower r;rw [if_neg h] at y;omega

def DistinctImports (F : List Gate) :=
  ∃ r ∈ affected F, ∃ s ∈ affected F, r ≠ s ∧
    ∃ a ∈ arrivals F r, ∃ b ∈ arrivals F s, signal F a ≠ signal F b

theorem fork92 (p : Valid F) (l : F.length ≤ 77) (v : routedCost F ≤ 92) :
    routedCost F = 92 ∧ ((SplitCase F ∧ DistinctImports F) ∨ Ripple.Focus92 F) := by
  obtain ⟨c,d⟩ := Ripple.edgeCases p l v
  refine ⟨c,d.imp_left fun k => ⟨k,?_⟩⟩
  have e : ∃ r s, affected F = [r,s] := by
    have a := k.1
    match y : affected F with
    | [] => simp [y] at a
    | [_] => simp [y] at a
    | [r,s] => exact ⟨r,s,rfl⟩
    | _::_::_::_ => simp [y] at a
  obtain ⟨r,s,h⟩ := e
  have x : r ∈ affected F := by simp [h]
  have y : s ∈ affected F := by simp [h]
  have nd : (affected F).Nodup := (show blocks.Nodup by decide).filter _
  have ne : r ≠ s := by simpa [h] using nd
  obtain ⟨_,a,T,m,n,A⟩ := k.2 _ x
  obtain ⟨_,b,U,_,_,B⟩ := k.2 _ y
  have tne : T ≠ U := by
    intro z;subst U
    obtain ⟨t,j,d⟩ := laneStage p m n
    have q : Global F t T := by
      refine ⟨p,m,j,d,n,?_⟩
      intro i w u
      have q := affectedOf p u
      rw [h,List.mem_cons,List.mem_singleton] at q
      rcases q with rfl|rfl
      · exact A _ u
      exact B _ u
    have := q.twoBlocks ne (by omega) (by omega);omega
  obtain ⟨u,a₁⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by omega)
  obtain ⟨w,b₁⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F s).length by omega)
  exact ⟨r,x,s,y,ne,u,a₁,w,b₁,by rw [A _ a₁,B _ b₁];exact tne⟩

end
end MC.Cut.Strip.Fold
