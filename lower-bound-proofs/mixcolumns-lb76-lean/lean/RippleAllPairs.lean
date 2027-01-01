import RippleDoublePrice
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
variable {σ : Ink}

def nearHigh (r i : Nat) := i == r+1 || i == r+2

theorem sameBand (p : Valid F) (f : affected F = [r]) (k : r = 0 ∨ r = 3)
    (m : a ∈ arrivals F r) (v : d ∈ arrivals F r)
    (n : signal F a ∉ stage F) (t : signal F a ≠ signal F d) (eq : a.2 = d.2) :
    (∀ i ∈ positions, receives F a i → nearHigh r i) ∧
    (∀ i ∈ positions, receives F d i → nearHigh r i) := by
  obtain ⟨q,w,b,_⟩ := arrival.mp m
  obtain ⟨_,u,y,_⟩ := arrival.mp v
  obtain ⟨va,h,l,z,c⟩ := importedValue p m n
  have x : a.1 = r := by simpa [block,c] using b
  have ne : a.1 ≠ d.1 := fun a0 => t (by rw [Prod.ext a0 eq])
  have h0 := (sameBlock (List.mem_filter.mp w).1 (List.mem_filter.mp u).1 ne
    (b.trans y.symm)).resolve_right (fun l => c l.1)
  have dr : d.1 = r+1 := by have := h0.2;omega
  have vd : signal F d = rest (r+1) (val a.2) := by
    have bd : Basic F d := by unfold Basic;rw [←eq];exact ⟨h,l⟩
    rw [basicRest bd,dr,eq]
  have sh : seeAt (r+1) (val a.2) ≠ 0 := by
    intro g;apply t;rw [va,vd,Flow.rest,g];simp
  rw [x] at z
  have o (i) (s : i ∈ positions) (e : usedAt F i (val a.2)) (dif : i ≠ r) :
      nearHigh r i := by
    by_cases g : block i = r
    · rcases k with rfl|rfl <;> simp [block,dropHigh] at g <;> simp [nearHigh] <;> split at g <;> omega
    have vis := withinBlock p s (Harbor.clean f s g) (tailVal (List.mem_map_of_mem q)) (nonstage w) e
    apply Classical.byContradiction;intro h
    have table : ∀ r ∈ [0,3], ∀ i ∈ positions, ¬nearHigh r i →
        Lens.window (r+1) &&& Lens.window i &&& Lens.window r =
        Lens.window (r+1) &&& Lens.window i := by native_decide
    have g := table r (by simpa using k) i s h
    unfold seeAt at sh vis z;bv_decide
  constructor
  · intro i s r1
    refine o i s r1.1 ?_;intro g;subst i;apply r1.2;rw [va];exact z
  intro i s r1
  refine o i s (by rw [eq];exact r1.1) ?_
  intro g;subst i;apply r1.2;rw [vd];unfold Flow.rest seeAt;unfold seeAt at z;bv_decide

theorem mixedPairAny (p : Valid F) (f : affected F = [r]) (k : r = 0 ∨ r = 3)
    (c : ∀ k, k ∈ arrivals F r ↔ k = a ∨ k = d)
    (n : signal F a ∉ stage F) (t : signal F a ≠ signal F d)
    (h : (∃ j ∈ blocks, Cluster F r j) ∨ Basic F d) : 78 ≤ F.length := by
  have m := (c a).mpr (.inl rfl)
  have v := (c d).mpr (.inr rfl)
  by_cases eq : a.2 = d.2
  · obtain ⟨u,w⟩ := sameBand p f k m v n t eq
    obtain ⟨ρ,e⟩ := editExists p
    have a1 := priceBoth p f c e _ _ u w
    have z : sum2 (nearHigh r) (nearHigh r) ≤ 10 := by rcases k with rfl|rfl <;> decide
    have b : 2 ≤ savings F ρ := by
      obtain ⟨o,l⟩ := (ordinaryStrict p r).consumer (mixedRoot p m n).1
      have ne := spare (basicOf p m n) (mixedRoot p m n).1.1 l.2.1
      have y : a.2 ∈ F.filter (removed F ρ) := List.mem_filter.mpr ⟨(arrival.mp m).1,e.saves p m⟩
      have u : o.2 ∈ F.filter (removed F ρ) :=
        List.mem_filter.mpr ⟨l.1.1,freeChild (vanish p e m n) l⟩
      exact subLen (show [o.2,a.2].Nodup by simp [ne])
        (show [o.2,a.2] ⊆ F.filter (removed F ρ) by simp [u,y])
    have small (j) : extra F j ≤ 1 := by unfold extra;split <;> decide
    have := small a;have := small d;omega
  by_cases u : Basic F d
  · exact basicSplit p f k c n u eq
  obtain ⟨j,y,b⟩ := h.resolve_right u
  exact mixed78 p f c n u y b

/-- One affected block with exactly two entries, without any routed-cost cutoff. -/
theorem allPairs (p : Valid F) (f : affected F = [r]) (e : arrivals F r = [a,d]) :
    78 ≤ F.length := by
  apply Nat.le_of_not_gt;intro l
  have k := pairedOnly p f (by omega)
  have t : signal F a ≠ signal F d := by
    intro u;obtain ⟨_,_,_,w⟩ := Portals.common p f (by simp [e,u]);have := w.floor.1;omega
  have h : (∃ j ∈ blocks, Cluster F r j) ∨ Basic F a ∧ Basic F d := by
    rcases pairUsed p f e with v|⟨_,_,v,w,b⟩
    · exact .inl v
    exact .inr (dedicatedBoth p f e v w b)
  by_cases x : signal F a ∈ stage F
  · by_cases y : signal F d ∈ stage F
    · have ma : a ∈ arrivals F r := by simp [e]
      have md : d ∈ arrivals F r := by simp [e]
      have ne := Harbor.distinct p ma md x y t
      rcases h with ⟨j,v,b⟩|⟨l1,l2⟩
      · have := clustered p f e x y ne v b;omega
      obtain ⟨j,m,u⟩ := basicBand p f ma l1 (by
        intro z w q;simp [e] at w;rcases w with rfl|rfl
        · rfl
        exact (ne q.symm).elim) k
      obtain ⟨i,b,v⟩ := basicBand p f md l2 (by
        intro z w q;simp [e] at w;rcases w with rfl|rfl
        · exact (ne q).elim
        rfl) k
      have := twoPrice p f e x y _ _ u v ne
      have := bandPair _ (by simpa using k : r ∈ [0,3]) _ m _ b
      omega
    exact Nat.not_le_of_gt l (mixedPairAny p f k (a:=d) (d:=a) (by simp [e,or_comm]) y
      (Ne.symm t) (h.imp_right And.left))
  exact Nat.not_le_of_gt l (mixedPairAny p f k (by simp [e]) x t (h.imp_right And.right))

end
end MC.Cut.Strip.Ripple
