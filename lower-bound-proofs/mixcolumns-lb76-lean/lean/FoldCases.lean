import FoldTriangle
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
variable {o : Spot}

theorem toLine (p : Valid F) (h : affected F = [r]) (v : T ∈ stage F) (w : t ∈ positions)
    (l : localTo t T) (z : ∀ a ∈ arrivals F r, signal F a = T) :
    Portals.Profile F r t t (EitherZero T) := by
  refine ⟨p,h,monoFault w ⟨.inl rfl,fun a b => xorClosed a b⟩ ?_ ?_,fun a m => .inr (z _ m)⟩
  · rintro _ (rfl|rfl)
    · simp [localTo]
    exact l
  intro x b n;rw [Or.resolve_left b n];exact v

theorem one81 (p : Valid F) (h : affected F = [r]) (v : arrivals F r = [a]) : 81 ≤ F.length := by
  by_cases z : signal F a ∈ stage F
  · obtain ⟨t,w⟩ := oneStage p z (arrival.mp (show a ∈ arrivals F r by simp [v])).2.2.2
    have q : Portals.Profile F r t t (EitherZero (signal F a)) :=
      ⟨p,h,w,by simp only [v,List.mem_singleton];rintro _ rfl;exact .inr rfl⟩
    have e := q.physical;rw [v,List.length_cons,List.length_nil] at e
    have := q.solo v;omega
  exact mixed81 p h v z

def special (F : List Gate) (r : Nat) :=
  ∃ T, Line F r 7 T ∧ ¬dot 15 (nib 7 T) ∧ Forked F r ∧
    (arrivals F r).length = 2 ∧
    (∀ f : Nib, dot f (nib 7 T) →
      10 ≤ (extra (book F 7) (nib 7 T) f).length + damage true f) ∧
    (F.filter (spare F 7 T)).length = 2 ∧ Routes.absent F = 0

theorem uniform (p : Valid F) (h : affected F = [r]) (v : T ∈ stage F)
    (z : ∀ a ∈ arrivals F r, signal F a = T) (e : 2 ≤ (arrivals F r).length) :
    80 ≤ F.length ∧ (F.length = 80 → r = 2 ∧ special F r) ∧
    (3 ≤ (arrivals F r).length → 81 ≤ F.length) ∧
    (r ≠ 2 → 82 ≤ F.length) := by
  obtain ⟨_,a,m⟩ := firstArrival p h
  have ne : T ≠ 0 := by rw [←z _ m];exact (arrival.mp m).2.2.2
  obtain ⟨t,w,l⟩ := laneStage p v ne
  have q := toLine p h v w l z
  obtain ⟨b,k⟩ := q.exactPrice
  rcases (k.resolve_left fun y => y.1 rfl).2 with g|⟨_,_,c⟩
  · exact ⟨by omega,by omega,by omega,by omega⟩
  have a1 : Line F r t T :=
    ⟨p,h,v,w,l,z,by rcases c with ⟨_,rfl⟩|⟨j,rfl⟩ <;> omega⟩
  have y := a1.bound
  rcases c with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · simp only [limitCost,show (2 == 7) = false by decide,Bool.false_eq_true,↓reduceIte] at y
    split at y <;> exact ⟨by omega,by omega,by omega,by omega⟩
  have d := a1.cheap
  have w1 := a1.savings
  simp only [limitCost,show (7 == 7) = true by decide,↓reduceIte] at d
  by_cases u : dot 15 (nib 7 T)
  · rw [if_pos u] at d;exact ⟨by omega,by omega,by omega,by omega⟩
  rw [if_neg u] at d
  refine ⟨by omega,?_,by omega,by omega⟩
  intro g
  refine ⟨rfl,T,a1,u,?_,by omega,?_,by omega,by omega⟩
  · apply Classical.byContradiction;intro n
    have c : corner 2 7 := by decide
    have k1 : Net F 2 7 (EitherZero T) := ⟨q,fun a m => by rw [z a m];exact l,offCorner c⟩
    have := k1.six n c (by omega);omega
  intro f j
  have a2 := a1.price j
  rw [show (7 == 7) = true by decide] at a2;omega

theorem equal80 (p : Valid F) (h : affected F = [r]) (v : arrivals F r = [a,d])
    (e : signal F a = signal F d) : 80 ≤ F.length ∧ (F.length = 80 → r = 2 ∧ special F r) ∧
      (r ≠ 2 → 82 ≤ F.length) := by
  have nd : (arrivals F r).Nodup := (slotsDistinct p).filter _
  have k := equalStage p (r:=r) (a:=a) (d:=d) (by simp [v]) (by simp [v]) (by simpa [v] using nd) e
  have y := uniform p h k (by simp [v,e]) (by simp [v])
  exact ⟨y.1,y.2.1,y.2.2.2⟩

theorem triangle82 (p : Valid F) (h : affected F = [r]) (v : arrivals F r = [a,d,o])
    (z : ∀ b ∈ arrivals F r, signal F b ∈ stage F)
    (l : signal F a ^^^ signal F d ^^^ signal F o = 0) (b : ¬Forked F r) :
    82 ≤ F.length := by
  have l1 := z a (by simp [v]);have l2 := z d (by simp [v]);have l3 := z o (by simp [v])
  have n (k) (u : k ∈ arrivals F r) : signal F k ≠ 0 := (arrival.mp u).2.2.2
  have n1 := n a (by simp [v]);have n2 := n d (by simp [v]);have n3 := n o (by simp [v])
  obtain ⟨t,w,y⟩ := laneStage p l1 n1
  obtain ⟨s,k,x⟩ := laneStage p l2 n2
  obtain ⟨j,c,g⟩ := laneStage p l3 n3
  obtain rfl := sameLane w y n1 k x n2 c g l
  have lane (u) (m : plane (signal F a) (signal F d) u) : localTo t u := by
    unfold plane at m;unfold localTo at x y ⊢;bv_decide
  have q : Portals.Profile F r t t (plane (signal F a) (signal F d)) := by
    refine ⟨p,h,monoFault w (planeSpace _ _) lane ?_,?_⟩
    · intro u m z;rcases Or.resolve_left m z with rfl|rfl|rfl
      · exact l1
      · exact l2
      rwa [show signal F a ^^^ signal F d = signal F o by bv_decide]
    simp [v,plane];bv_decide
  obtain ⟨a1,a2⟩ := q.exactPrice
  have k1 : (arrivals F r).length = 3 := by simp [v]
  rcases (a2.resolve_left fun y => y.1 rfl).2 with s|⟨_,_,s⟩
  · omega
  have r1 : Net F r t (plane (signal F a) (signal F d)) :=
    ⟨q,fun a m => lane _ (q.imports _ m),offCorner s⟩
  exact r1.six b s (by omega)

end
end MC.Cut.Strip.Fold
