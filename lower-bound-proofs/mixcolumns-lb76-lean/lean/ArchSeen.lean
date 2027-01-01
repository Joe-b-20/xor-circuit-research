import ArchDamage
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
variable {w : Nat} {X Y : Mask}
namespace Bridge
theorem seenArm (q : Global F 7 T) (m : a ∈ arrivals F r) : a.2 ∈ chargedArms F T := by
  rw [←q.imports _ _ m]
  exact readsSignal q.good m (by rw [q.imports _ _ m];exact q.st)

theorem places (q : Global F 7 T) (s : j ∈ positions) (b : Seen F T j i g) :
    (j = 1 ∧ i = 2) ∨ (j = 3 ∧ i = 2) ∨ (j = 4 ∧ (i = 2 ∨ i = 5)) ∨ (j = 7 ∧ i = 6) := by
  obtain ⟨x,u,n⟩ := b
  obtain ⟨m,v,_⟩ := arrival.mp x
  have y : i ∈ positions := (List.mem_filter.mp v).1
  have f : ¬Portals.view i 7 := by
    have h : seeAt i T = 0 := by rw [←q.imports _ _ x];exact hidden q.good x
    intro o;rw [viewLaw y q.pos q.lane,if_pos o] at h;exact q.ne h
  have l : Portals.view j 7 := by
    apply Classical.byContradiction;intro t
    exact n ((viewLaw s q.pos q.lane).trans (if_neg t))
  have d : Lens.window i &&& Lens.window j ≠ 0 := by
    intro h
    have M : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
    have N : val g ∉ stage F := nonstage v
    have A := q.part y M N (used v)
    have C := q.light s M N u n
    have H : val g = 0 ∨ val g = T := by
      unfold EitherZero Flow.rest at A
      unfold seeAt at A C;bv_decide
    exact H.elim (Flow.nonzero q.good v) (fun eq => N (eq.symm ▸ q.st))
  exact (show ∀ j ∈ positions, ∀ i ∈ positions, ¬Portals.view i 7 → Portals.view j 7 →
    Lens.window i &&& Lens.window j ≠ 0 →
    (j = 1 ∧ i = 2) ∨ (j = 3 ∧ i = 2) ∨ (j = 4 ∧ (i = 2 ∨ i = 5)) ∨
    (j = 7 ∧ i = 6) by native_decide) _ s _ y f l d

theorem twoOnly (q : Global F 7 T) (l : F.length ≤ 79)
    (a : g ∈ chargedArms F T) (b : h ∈ chargedArms F T) (ne : g ≠ h) :
    (chargedArms F T).length = 2 ∧ ∀ k ∈ chargedArms F T, k = g ∨ k = h := by
  have w := linePrice q
  have r := priceUpper 7 (nib 7 T)
  have z : [g,h] ⊆ chargedArms F T := by simp [a,b]
  have v : 2 ≤ (chargedArms F T).length := subLen (by simp [ne]) z
  refine ⟨by omega,?_⟩
  intro k m
  apply Classical.byContradiction;intro o
  have y : 3 ≤ (chargedArms F T).length :=
    subLen (show [k,g,h].Nodup by simp [ne,show k ≠ g from fun e => o (.inl e),
      show k ≠ h from fun e => o (.inr e)]) (List.cons_subset.mpr ⟨m,z⟩)
  omega

theorem allSeen (q : Global F 7 T) (l : F.length ≤ 79) (sj : j ∈ positions) (sk : t ∈ positions)
    (a : Seen F T j i g) (b : Seen F T t w h) (ne : g ≠ h) (m : d ∈ arrivals F r) :
    r = block i ∨ r = block w := by
  obtain ⟨y,u⟩ := d
  rcases (twoOnly q l (seenArm q a.1) (seenArm q b.1) ne).2 _ (seenArm q m) with v|v
  · change u = g at v;subst u
    left;apply Classical.byContradiction;intro z
    exact a.2.2 (q.blind z m a.1 sj a.2.1)
  change u = h at v;subst u
  right;apply Classical.byContradiction;intro z
  exact b.2.2 (q.blind z m b.1 sk b.2.1)

theorem entryAt (p : Valid F) (m : r ∈ affected F) : ∃ a, a ∈ arrivals F r := by
  obtain ⟨i,j,h,k,_,a⟩ := originIn p (r:=r) (of_decide_eq_true (List.mem_filter.mp m).2)
  exact ⟨(j,h),(fromEntry p (r:=r) (a:=(j,h)) (t:=i) (entryMem.mpr ⟨a,k⟩)).1⟩

theorem exclusive (q : Global F 7 T) (l : F.length ≤ 79) (e : Edit F ρ) :
    damages ρ 1 = 0 ∨ damages ρ 3 = 0 := by
  by_cases u : damages ρ 1 = 0
  · exact .inl u
  right;apply Classical.byContradiction;intro v
  obtain ⟨i,g,a⟩ := sourceOf q e (by decide : 1 ∈ positions) u
  obtain ⟨w,h,b⟩ := sourceOf q e (by decide : 3 ∈ positions) v
  have y := places q (by decide) a
  have z := places q (by decide) b
  have ei : i = 2 := by omega
  have ew : w = 2 := by omega
  subst i w
  have ne : g ≠ h := by
    intro eq;subst h
    obtain ⟨m,t,_⟩ := arrival.mp a.1
    have M : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
    have N : val g ∉ stage F := nonstage t
    have A := q.part (by decide : 2 ∈ positions) M N (used t)
    have B := q.light (by decide : 1 ∈ positions) M N a.2.1 a.2.2
    have C := q.light (by decide : 3 ∈ positions) M N b.2.1 b.2.2
    have E : Lens.window 2 &&& Lens.window 1 &&& Lens.window 3 = 0 := by decide
    have H : val g = 0 ∨ val g = T := by
      unfold EitherZero Flow.rest at A;unfold seeAt at A B C;bv_decide
    exact H.elim (Flow.nonzero q.good t) (fun eq => N (eq.symm ▸ q.st))
  have k : affected F ⊆ [block 2] := by
    intro r m
    obtain ⟨d,md⟩ := entryAt q.good m
    have h := allSeen q l (by decide) (by decide) a b ne md
    exact List.mem_singleton.mpr (h.elim id id)
  have j := subLen (show (affected F).Nodup from (show blocks.Nodup by decide).filter _) k
  have := minimumTwo q.good l
  rw [List.length_singleton] at j;omega
end Bridge

end
end MC.Cut.Strip.Fold
