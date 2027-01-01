import HarborOrigin
namespace MC.Cut.Strip.Harbor
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals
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

/-- An upper estimate of the number of output corrections. It can
also be used with a superset of the receiving groups. -/
def receives (F : List Gate) (a : Spot) (i : Nat) :=
  usedAt F i (val a.2) ∧ seeAt i (signal F a) ≠ 0

def fee2 (c d : Bool) : Nat := if c then if d then 5 else 4 else if d then 4 else 0
def sum2 (u v : Nat → Bool) := (positions.map fun i => fee2 (u i) (v i)).sum

theorem patchLarger {m n : Nat} (l : Makes I i m) (z : m ≤ n) : Makes I i n := by
  obtain ⟨K,u,h,a⟩ := l
  exact ⟨K,u,Nat.le_trans h z,a⟩

theorem wrongSize (ρ : Mask → Mask) (s : i ∈ positions) : damages ρ i ≤ 4 := by
  have h := (show ∀ j ∈ positions, (primary (col j)).length = 4 by native_decide) i s
  exact Nat.le_trans (List.length_filter_le _ _) (Nat.le_of_eq h)

theorem onShelf (F : List Gate) (ρ : Mask → Mask) (i : Nat) (l : x = 0 ∨ x ∈ stage F) :
    x ∈ stockFor F ρ i := List.mem_append_right _ (List.mem_cons.mpr l)

theorem patchPlane (s : i ∈ positions) (has : ∀ x ∈ primary (col i), ρ x ∈ I) {c d : Bool}
    (h : ∀ z ∈ primary (col i), plane x y (diff ρ z))
    (w : x ∈ I) (v : y ∈ I)
    (l : ¬c → x = 0) (k : ¬d → y = 0) : Makes I i (fee2 c d) := by
  have t := wrongSize ρ s
  have z (u) (m : u ∈ wrong ρ i) : diff ρ u = x ∨ diff ρ u = y ∨ diff ρ u = x ^^^ y := by
    obtain ⟨e,n⟩ := List.mem_filter.mp m
    have ne := bne_iff_ne.mp n
    exact (h _ e).resolve_left (by unfold diff;bv_decide)
  by_cases g : c ∧ d
  · refine patchLarger (byKeys (ρ:=ρ) (G:=[(x,y)]) has ⟨w,v,True.intro⟩ ?_) ?_
    · intro u m
      rcases z _ m with e|e|e <;> rw [e]
      · exact List.mem_append_right _ w
      · exact List.mem_append_right _ v
      exact List.mem_cons_self
    simp [fee2,g.1,g.2] <;> omega
  have kv : x ^^^ y ∈ I := by
    by_cases e : c
    · simpa [k (fun m => g ⟨e,m⟩)] using w
    simpa [l e] using v
  refine patchLarger (byKeys (ρ:=ρ) (G:=[]) has True.intro ?_) ?_
  · intro u m
    rcases z _ m with e|e|e <;> rw [e]
    · exact w
    · exact v
    exact kv
  by_cases e : c
  · simp [fee2,e];split <;> omega
  by_cases f : d
  · simpa [fee2,e,f] using t
  have a0 : wrong ρ i = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro u m
    have j := z _ m;rw [l e,k f] at j
    have n := bne_iff_ne.mp (List.mem_filter.mp m).2
    unfold diff at j;bv_decide
  simp [damages,a0]

theorem twoPrice (p : Valid F) (f : affected F = [r]) (e : arrivals F r = [a,b'])
    (x : signal F a ∈ stage F) (y : signal F b' ∈ stage F)
    (u v : Nat → Bool)
    (l : ∀ i ∈ positions, receives F a i → u i)
    (w : ∀ i ∈ positions, receives F b' i → v i) (m : a.2 ≠ b'.2) :
    90 ≤ F.length + sum2 u v := by
  obtain ⟨ρ,q⟩ := editExists p
  have h := q.paidOnce p [a,b'] (by simp [m]) (fun _ z => ⟨r,by rwa [e]⟩)
  have k : 2 ≤ savings F ρ := h
  suffices ∀ i ∈ positions, Patch F ρ i (fee2 (u i) (v i)) by
    have d := q.price (B:=fun j => fee2 (u j) (v j)) p this
    unfold sum2;omega
  intro i s
  let K := fun (d : Spot) => if receives F d i then signal F d else 0
  have on (d) (a : signal F d ∈ stage F) : K d = 0 ∨ K d ∈ stage F := by
    unfold K;split
    · exact .inr a
    exact .inl rfl
  refine patchPlane s (fun _ m => haveOutput p ρ s m) ?_ (onShelf _ _ _ (on a x)) (onShelf _ _ _ (on b' y))
    (fun h => if_neg (fun z => h (l _ s z))) (fun h => if_neg (fun z => h (w _ s z)))
  intro z t
  apply q.outputSpan p s (planeSpace _ _) _ t
  intro g mg n j
  by_cases d : seeAt i (leak F g) = 0
  · exact .inl d
  have ne : leak F g ≠ 0 := by intro k;apply d;simp [seeAt,k]
  obtain ⟨k,z,h⟩ := erasedAt p f mg n ne
  have b : receives F (k,g) i := ⟨j,by rwa [h]⟩
  have A : seeAt i (leak F g) = K (k,g) := by
    unfold K;rw [if_pos b,←h]
    have u : signal F (k,g) ∈ stage F := by
      simp only [e,List.mem_cons,List.not_mem_nil,or_false] at z
      rcases z with rfl|rfl <;> assumption
    exact Lens.intact s ((stageInfo p.fr).2.2.1 _ u) b.2
  rw [A];simp only [e,List.mem_cons,List.not_mem_nil,or_false] at z
  rcases z with rfl|rfl
  · exact .inr (.inl rfl)
  exact .inr (.inr (.inl rfl))

end
end MC.Cut.Strip.Harbor
