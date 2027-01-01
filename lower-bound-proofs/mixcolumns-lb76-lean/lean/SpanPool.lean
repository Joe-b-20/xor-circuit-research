import SpanCost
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
def Active (F : List Gate) (r : Nat) (g : Gate) :=
  ∃ j ∈ positions, block j = r ∧ ∃ i, Impact F 7 j i g

def pool (F : List Gate) (r : Nat) := F.filter (fun g => decide (Active F r g))

theorem exclusiveBlock (p : Valid F) (q : Only F 7) (u : Active F r g) (v : Active F s g) :
    r = s := by
  obtain ⟨j,a,rfl,i,h⟩ := u
  obtain ⟨k,b,rfl,_,w⟩ := v
  have m : g ∈ F := (arrival.mp h.1).1
  have t : i ∈ usesAt F g := (arrival.mp h.1).2.1
  have z := intersection p (by decide : 7 ∈ positions) q.signals a b b
    (show val g ∈ wires F from tailVal (List.mem_map_of_mem m))
    (nonstage t) h.2.1 w.2.1 w.2.1
  exact (show ∀ i ∈ positions, ∀ j ∈ positions, Portals.view i 7 → Portals.view j 7 →
    joint 7 i j j → block i = block j by native_decide) _ a _ b h.2.2 w.2.2 z

theorem memPool (s : j ∈ positions) (u : Impact F 7 j i g) : g ∈ pool F (block j) :=
  List.mem_filter.mpr ⟨(arrival.mp u.1).1,decide_eq_true ⟨j,s,rfl,i,u⟩⟩

theorem poolSum (p : Valid F) (q : Only F 7) (e : Edit F ρ) :
    (pool F 0).length + (pool F 3).length + (pool F 7).length ≤ savings F ρ := by
  have nd (r) : (pool F r).Nodup := (gatesND p.fr).filter _
  have act (r g) (m : g ∈ pool F r) : Active F r g := of_decide_eq_true (List.mem_filter.mp m).2
  have sep (r s) (k : r ≠ s) (g) (m : g ∈ pool F r) (h) (n : h ∈ pool F s) : g ≠ h := by
    rintro rfl;exact k (exclusiveBlock p q (act _ _ m) (act _ _ n))
  have dis : (pool F 0 ++ pool F 3 ++ pool F 7).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨nd _,nd _,sep _ _ (by decide)⟩,nd _,?_⟩
    intro g m h n
    rcases List.mem_append.mp m with a|a
    · exact sep 0 7 (by decide) g a h n
    exact sep 3 7 (by decide) g a h n
  have sub (r g) (m : g ∈ pool F r) : g ∈ F.filter (removed F ρ) := by
    obtain ⟨j,_,_,i,k⟩ := act _ _ m
    exact List.mem_filter.mpr ⟨(arrival.mp k.1).1,e.saves p k.1⟩
  have z : (pool F 0 ++ pool F 3 ++ pool F 7) ⊆ F.filter (removed F ρ) := by
    intro g m
    simp only [List.mem_append] at m
    rcases m with (m|m)|m <;> exact sub _ _ m
  simpa only [List.length_append] using subLen dis z

theorem perGroup (p : Valid F) (q : Only F 7) (e : Edit F ρ) (s : j ∈ positions) :
    damages ρ j ≤ 4 * (pool F (block j)).length := by
  by_cases h : damages ρ j = 0
  · omega
  obtain ⟨i,g,v⟩ := witness p q (by decide) e s h
  have := List.length_pos_of_mem (memPool s v)
  have := wrongSize ρ s
  omega

theorem uniqueSignal (p : Valid F) (q : Only F 7) (s : j ∈ positions) (_w : r ∈ positions)
    (u : Impact F 7 j i g) (v : Impact F 7 r t g) : signal F (i,g) = signal F (t,g) := by
  have U : i ∈ usesAt F g := (arrival.mp u.1).2.1
  have V : t ∈ usesAt F g := (arrival.mp v.1).2.1
  have m : g ∈ F := (arrival.mp u.1).1
  have a : i ∈ positions := (List.mem_filter.mp U).1
  have b : t ∈ positions := (List.mem_filter.mp V).1
  have z := intersection p (by decide : 7 ∈ positions) q.signals a b s
    (show val g ∈ wires F from tailVal (List.mem_map_of_mem m))
    (nonstage U) (Trail.used U) (Trail.used V) u.2.1
  have h : ∀ i ∈ positions, ∀ t ∈ positions, ∀ j ∈ positions, ¬Portals.view i 7 →
      ¬Portals.view t 7 → Portals.view j 7 → joint 7 i t j → i = t := by native_decide
  have d : i = t := h _ a _ b _ s (q.dark (a:=(i,g)) p (by decide) u.1)
    (q.dark (a:=(t,g)) p (by decide) v.1) u.2.2 z
  rw [d]

theorem oneMono (p : Valid F) (q : Only F 7) (e : Edit F ρ) (l : (pool F r).length = 1) :
    ∃ T, T ∈ stage F ∧ localTo 7 T ∧ T ≠ 0 ∧ ∀ j ∈ positions, block j = r → Mono ρ j T := by
  obtain ⟨g,d⟩ := List.length_eq_one_iff.mp l
  have m : g ∈ pool F r := by simp [d]
  have w : Active F r g := of_decide_eq_true (List.mem_filter.mp m).2
  obtain ⟨k,s,_,i,u⟩ := w
  refine ⟨_,onStage p q u.1,q.signals _ _ u.1,(arrival.mp u.1).2.2.2,?_⟩
  intro j sj y
  apply monoOf p q e sj
  intro t h v
  have n := memPool sj v
  rw [y,d] at n
  obtain rfl := List.mem_singleton.mp n
  exact uniqueSignal p q sj s v u

theorem cheapOutside (p : Valid F) (q : Only F 7) (e : Edit F ρ)
    (m : (pool F 0).length ≤ 1) (n : (pool F 7).length ≤ 1) : Outside F ρ := by
  intro i s a
  by_cases d : damages ρ i = 0
  · intro x h
    have y : ρ x = x := by
      apply Classical.byContradiction;intro ne
      have g : x ∈ wrong ρ i := List.mem_filter.mpr ⟨h,bne_iff_ne.mpr ne⟩
      have := List.length_pos_of_mem g;unfold damages at d;omega
    simp [Harbor.diff,y]
  obtain ⟨j,g,h⟩ := witness p q (by decide) e s d
  have z := sites p q s h
  have w : block i = 0 ∨ block i = 7 := by
    have v : i = 1 ∨ i = 3 ∨ i = 4 ∨ i = 7 := by omega
    rcases v with rfl|rfl|rfl|rfl <;> first | decide | exact (a (by decide)).elim
  have c := List.length_pos_of_mem (memPool s h)
  have b : (pool F (block i)).length = 1 := by rcases w with k|k <;> rw [k] at c ⊢ <;> omega
  obtain ⟨T,t,_,_,u⟩ := oneMono p q e b
  exact (u i s rfl).hand t
end SpanX

end
end MC.Cut.Strip.Fold
