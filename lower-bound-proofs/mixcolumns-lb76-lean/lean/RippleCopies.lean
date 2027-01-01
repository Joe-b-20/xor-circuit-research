import RippleReentry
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

def extra (F : List Gate) (a : Spot) : Nat := if signal F a ∈ stage F then 0 else 1

theorem spare (h : Basic F a)
    (s : Site F r z) (o : Child z.2 g) : g ≠ a.2 := by
  intro b;rw [b] at o
  apply nonstage s.2.1;rcases o with o|o
  · rw [o];exact h.1
  rw [o];exact h.2

theorem mergeZero (p : Valid F) (e : Edit F ρ)
    (m : a ∈ arrivals F r) (n : signal F a ∉ stage F)
    (v : d ∈ arrivals F r) (l : signal F d ∉ stage F)
    (ne : a.2 ≠ d.2) (u : Follows F r a z) (w : Follows F r d o) (q : z.2 = o.2) :
    ∃ i, ZeroAt F r seeAt (i,z.2) ∧ ρ (val z.2) = 0 := by
  have x := (ordinaryStrict p r).via (mixedRoot p m n).1 u
  have y := (ordinaryStrict p r).via (mixedRoot p v l).1 w
  have b := w.2.1;rw [←q] at b
  have k : val a.2 ≠ val d.2 := fun j => ne (sameGate p.fr (arrival.mp v).1 (arrival.mp m).1 j)
  have t : (val a.2 = z.2.1 ∧ val d.2 = z.2.2) ∨ (val a.2 = z.2.2 ∧ val d.2 = z.2.1) := by
    rcases u.2.1 with h|h <;> rcases b with c|c <;> bv_decide
  have eq : val z.2 = val a.2 ^^^ val d.2 := by unfold val at *;bv_decide
  have hz : ρ (val z.2) = 0 := by
    have l1 : arm F ρ z.2 (val a.2) = 0 := by simp [arm,vanish p e m n]
    have l2 : arm F ρ z.2 (val d.2) = 0 := by simp [arm,vanish p e v l]
    rw [e.rule _ u.1.1 (nonstage u.1.2.1),Harbor.join]
    rcases t with ⟨x,y⟩|⟨x,y⟩ <;> rw [x] at l1 <;> rw [y] at l2 <;> simp [l1,l2]
  have sel : ∀ i ∈ positions, ∀ j ∈ positions, block i = block j →
      Lens.window i &&& Lens.window j = Lens.window i ∨
      Lens.window i &&& Lens.window j = Lens.window j := by native_decide
  have c := sel _ (List.mem_filter.mp u.1.2.1).1 _ (List.mem_filter.mp w.1.2.1).1
    (u.1.2.2.trans w.1.2.2.symm)
  unfold seeAt at x y
  rcases c with c|c
  · exact ⟨z.1,⟨u.1,by change seeAt z.1 (val z.2) = 0;rw [eq];unfold seeAt;bv_decide⟩,hz⟩
  have s : Site F r (o.1,z.2) := by rw [q];exact w.1
  exact ⟨o.1,⟨s,by change seeAt o.1 (val z.2) = 0;rw [eq];unfold seeAt;bv_decide⟩,hz⟩

theorem duplicates (p : Valid F) (e : Edit F ρ)
    (m : a ∈ arrivals F r) (n : signal F a ∉ stage F)
    (v : d ∈ arrivals F r) (b : Basic F d)
    (ne : a.2 ≠ d.2) : 3 + extra F d ≤ savings F ρ := by
  have h := basicOf p m n
  let L := F.filter (removed F ρ)
  have x : a.2 ∈ L := List.mem_filter.mpr ⟨(arrival.mp m).1,e.saves p m⟩
  have y : d.2 ∈ L := List.mem_filter.mpr ⟨(arrival.mp v).1,e.saves p v⟩
  obtain ⟨z,u⟩ := (ordinaryStrict p r).consumer (mixedRoot p m n).1
  have z1 : z.2 ∈ L := List.mem_filter.mpr ⟨u.1.1,freeChild (vanish p e m n) u⟩
  have za := spare h (mixedRoot p m n).1.1 u.2.1
  have zd := spare b (mixedRoot p m n).1.1 u.2.1
  rw [extra];split
  · exact subLen (show [z.2,a.2,d.2].Nodup by simp [za,zd,ne])
      (show [z.2,a.2,d.2] ⊆ L by simp [x,y,z1])
  next t =>
    have add (g) (d1 : g ∈ L) (q : g ≠ z.2) (q1 : g ≠ a.2) (q2 : g ≠ d.2) :
        4 ≤ savings F ρ := subLen (show [g,z.2,a.2,d.2].Nodup by simp [q,q1,q2,za,zd,ne])
        (show [g,z.2,a.2,d.2] ⊆ L by simp [d1,x,y,z1])
    obtain ⟨o,w⟩ := (ordinaryStrict p r).consumer (mixedRoot p v t).1
    by_cases eq : z.2 = o.2
    · obtain ⟨i,zero,hz⟩ := mergeZero p e m n v t ne u w eq
      obtain ⟨k,vk⟩ := (ordinaryStrict p r).consumer zero
      have c : k.2 ≠ z.2 := fun l => irreflexive p u.1.1 (by
        have a0 : Child z.2 k.2 := vk.2.1;rwa [l] at a0)
      exact add _ (List.mem_filter.mpr ⟨vk.1.1,freeChild (a:=(i,z.2)) hz vk⟩) c
        (spare h zero.1 vk.2.1) (spare b zero.1 vk.2.1)
    exact add _ (List.mem_filter.mpr ⟨w.1.1,freeChild (vanish p e v t) w⟩) (Ne.symm eq)
      (spare h (mixedRoot p v t).1.1 w.2.1) (spare b (mixedRoot p v t).1.1 w.2.1)

end
end MC.Cut.Strip.Ripple
