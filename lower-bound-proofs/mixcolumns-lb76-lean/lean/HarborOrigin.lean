import HarborLeaks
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

theorem affectedOf (p : Valid F) (d : a ∈ arrivals F r) : r ∈ affected F := by
  obtain ⟨m,u,y,n⟩ := arrival.mp d
  obtain ⟨t,k⟩ := bitOf n
  obtain ⟨j,h,b,w,v⟩ := Flow.reaches (D:=atBlock r) p y ((portBit p m u).mp k)
  have q : rest j (val h) ≠ 0 := by
    have z := restBit.mpr ⟨w.2.2.1,v⟩;intro l;rw [l] at z;simp at z
  refine List.mem_filter.mpr ⟨y ▸ blockMem (List.mem_filter.mp u).1,decide_eq_true
    ⟨j,h,w.1,w.2.1,b,?_⟩⟩
  intro e;apply q;simp [Flow.rest,e]

theorem originArm (p : Valid F) (m : g ∈ F) (n : val g ∉ stage F)
    (h : x = g.1 ∨ x = g.2) (e : omitArm F g x) :
    ∃ i, (i,g) ∈ arrivals F (block i) ∧ rawIn F i x = x ∧ x ≠ 0 := by
  obtain ⟨s,w⟩ := e
  have d : ∃ i ∈ positions, usedAt F i (val g) ∧ seeAt i x ≠ x := by
    apply Classical.byContradiction;intro o;apply w;intro i t v
    exact Classical.byContradiction fun k => o ⟨i,t,v,k⟩
  obtain ⟨i,t,v,d⟩ := d
  obtain ⟨k,b,c⟩ := Lens.getBit d
  let j := place F (val g) i
  have a : j ∈ usesAt F g := charged t v n
  have y : awayAt j k := moved b
  have l : Lens.entry F k j g := ⟨m,a,y,by
    rcases h with rfl|rfl
    · exact .inl ⟨s,c⟩
    exact .inr ⟨s,c⟩⟩
  have z := (portBit p m a).mpr l
  have u : (rawIn F j x).getLsbD k := rawBit.mpr ⟨s,y,c⟩
  exact ⟨j,arrival.mpr ⟨m,a,rfl,by intro f;rw [f] at z;simp at z⟩,
    ((rawCases p (List.mem_filter.mp a).1 x).resolve_left
      (fun l => by rw [l] at u;simp at u)).2,by intro f;rw [f] at c;simp at c⟩

theorem lostAt (p : Valid F) (u : i ∈ usesAt F g) (x : Mask) (d : rawIn F i x ≠ 0) :
    lost F g x = rawIn F i x := by
  obtain ⟨a,h⟩ := (rawCases p (List.mem_filter.mp u).1 x).resolve_left d
  rw [h];apply if_pos
  refine ⟨a,fun y => d ?_⟩
  simp [rawIn,a,Flow.rest,y _ (List.mem_filter.mp u).1 (used u)]

theorem erasedAt (p : Valid F) (z : affected F = [r]) (m : g ∈ F) (n : val g ∉ stage F)
    (y : leak F g ≠ 0) :
    ∃ i, (i,g) ∈ arrivals F r ∧ signal F (i,g) = leak F g := by
  have l (x) (h : x = g.1 ∨ x = g.2) (v : lost F g x ≠ 0) :
      ∃ i, (i,g) ∈ arrivals F r ∧ rawIn F i x ≠ 0 := by
    have e : omitArm F g x := Classical.byContradiction fun t => v (if_neg t)
    obtain ⟨i,a,w,b⟩ := originArm p m n h e
    have c := affectedOf p a;rw [z,List.mem_singleton] at c
    exact ⟨i,c ▸ a,by rwa [w]⟩
  have down (x) (i j) (a : (i,g) ∈ arrivals F r) (b : (j,g) ∈ arrivals F r)
      (o : i ≤ j) (c : rawIn F j x ≠ 0) : rawIn F i x ≠ 0 := by
    obtain ⟨t,v⟩ := bitOf c
    obtain ⟨w,h,s⟩ := rawBit.mp v
    have k : awayAt i t := by
      by_cases e : i = j
      · rwa [e]
      obtain ⟨_,u,f,_⟩ := arrival.mp a
      obtain ⟨_,d,q,_⟩ := arrival.mp b
      have r := sameBlock (List.mem_filter.mp u).1 (List.mem_filter.mp d).1 e (f.trans q.symm)
      change dropHigh j ∧ i = j-1 ∨ dropHigh i ∧ j = i-1 at r
      rcases r with ⟨t,rfl⟩|⟨_,v⟩
      · exact prevAway t h
      omega
    have u : (rawIn F i x).getLsbD t := rawBit.mpr ⟨w,k,s⟩
    intro b;rw [b] at u;simp at u
  have v (i) (a : (i,g) ∈ arrivals F r)
      (h : lost F g g.1 ≠ 0 → rawIn F i g.1 ≠ 0)
      (k : lost F g g.2 ≠ 0 → rawIn F i g.2 ≠ 0) : signal F (i,g) = leak F g := by
    have t (x) (b : lost F g x ≠ 0 → rawIn F i x ≠ 0) : rawIn F i x = lost F g x := by
      by_cases c : rawIn F i x = 0
      · exact c.trans (Classical.byContradiction fun n => b n c).symm
      exact (lostAt p (arrival.mp a).2.1 x c).symm
    simp only [Portals.signal,Flow.incoming,leak,t _ h,t _ k]
  by_cases a : lost F g g.1 = 0
  · obtain ⟨i,e,h⟩ := l _ (.inr rfl) (by simpa [leak,a] using y)
    exact ⟨i,e,v i e (fun k => (k a).elim) (fun _ => h)⟩
  obtain ⟨i,e,h⟩ := l _ (.inl rfl) a
  by_cases b : lost F g g.2 = 0
  · exact ⟨i,e,v i e (fun _ => h) (fun k => (k b).elim)⟩
  obtain ⟨j,d,k⟩ := l _ (.inr rfl) b
  rcases Nat.le_total i j with o|o
  · exact ⟨i,e,v i e (fun _ => h) (fun _ => down _ i j e d o k)⟩
  exact ⟨j,d,v j d (fun _ => down _ j i d e o h) (fun _ => k)⟩

end
end MC.Cut.Strip.Harbor
