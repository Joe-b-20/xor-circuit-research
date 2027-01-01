import SpanDamage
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
/-- Maps may differ by block. On a wire that must be shared they must agree. -/
structure Scheme (F : List Gate) (ρ : Mask → Mask) (R : Nat → Mask → Mask) : Prop where
  zero : ∀ i, R i 0 = 0
  add : ∀ i x y, R i (x ^^^ y) = R i x ^^^ R i y
  keep : ∀ i ∈ positions, ∀ x, seeAt i x = x → seeAt i (R i x) = R i x
  agree : ∀ x ∈ wires F, x ∉ stage F →
    ∀ i ∈ positions, ∀ j ∈ positions, usedAt F i x → usedAt F j x → R i (ρ x) = R j (ρ x)

variable {R : Nat → Mask → Mask}
def Installed (F : List Gate) (P : Bundle.Plan) (R : Nat → Mask → Mask) :=
  ∀ i ∈ positions, ∀ x ∈ stage F, R i x ∈ top P

def Stored (F : List Gate) (P : Bundle.Plan) (ρ : Mask → Mask) (R : Nat → Mask → Mask) (x : Mask) :=
  ∀ i ∈ positions, usedAt F i x → Have F P x (R i (ρ x))

theorem start (e : Edit F ρ) (v : Installed F P R) (h : x ∈ stage F) : Stored F P ρ R x := by
  intro i s _
  rw [e.stable _ h]
  exact .base (v i s x h)

theorem Scheme.step (p : Valid F) (e : Edit F ρ) (q : Scheme F ρ R) (b : Build F P)
    (v : Installed F P R) (m : g ∈ F) (n : val g ∉ stage F)
    (l : Stored F P ρ R g.1) (h : Stored F P ρ R g.2) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Stored F Q ρ R (val g) ∧
      Bundle.totalCost Q + (if removed F ρ g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  by_cases ow : ∃ i ∈ positions, usedAt F i (val g)
  case neg =>
    exact ⟨P,b,stays _,fun i s u => (ow ⟨i,s,u⟩).elim,by split <;> omega⟩
  obtain ⟨i,s,u⟩ := ow
  have a (x) (k : Stored F P ρ R x) (d : ∀ j ∈ positions, usedAt F j (val g) → usedAt F j x) :
      Have F P (val g) (R i (arm F ρ g x)) := by
    unfold arm;split
    · rw [q.zero];exact .base List.mem_cons_self
    exact (k i s (d _ s u)).sub d
  have c := a _ l fun _ sj z => (p.closed _ m _ sj z).1
  have d := a _ h fun _ sj z => (p.closed _ m _ sj z).2
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  have eq := q.agree _ w n i s
  have store (Q : Bundle.Plan) (y : Have F Q (val g) (R i (ρ (val g)))) :
      Stored F Q ρ R (val g) := by
    intro j sj z;rw [← eq j sj u z];exact y
  have rule := congrArg (R i) (e.rule g m n)
  rw [Harbor.join,q.add] at rule
  by_cases o : removed F ρ g
  · refine ⟨P,b,stays _,store _ ?_,by simp [o]⟩
    rcases (of_decide_eq_true o).2 with z|z|z|z|z
    · rw [z,q.zero];exact .base List.mem_cons_self
    · exact .base (v i s _ z)
    · rw [rule,z,q.zero];simpa using d
    · rw [rule,z,q.zero];simpa using c
    exact (z ⟨i,s,u⟩).elim
  have ft : Fits F (val g) (R i (ρ (val g))) := by
    intro j sj z
    rw [eq j sj u z]
    exact q.keep _ sj _ (e.fits p w n j sj z)
  rw [rule] at ft
  obtain ⟨Q,y,k,t,r⟩ := b.step c d ft
  exact ⟨Q,y,k,store _ (rule.symm ▸ t),by rw [if_neg o,Nat.add_zero];exact r⟩

theorem Scheme.allocateMore (p : Valid F) (e : Edit F ρ) (q : Scheme F ρ R)
    (b : Build F P) (v : Installed F P R) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ (∀ x ∈ wires F, Stored F Q ρ R x) ∧
      Bundle.totalCost Q + savings F ρ + kept F ≤ Bundle.totalCost P + F.length := by
  suffices ∀ G, wellFormed G → G ⊆ F →
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ Installed F Q R ∧ (∀ x ∈ wires G, Stored F Q ρ R x) ∧
      Bundle.totalCost Q + (G.filter (removed F ρ)).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤ Bundle.totalCost P + G.length by
    obtain ⟨Q,c,t,_,k,z⟩ := this _ p.ok.1 (List.Subset.refl _)
    exact ⟨Q,c,t,k,z⟩
  intro G
  induction G with
  | nil =>
    intro _ _
    exact ⟨P,b,List.Subset.refl _,v,fun _ m => start e v ((stageInfo p.fr).1 m),by simp⟩
  | cons g G ih =>
    intro w sub
    obtain ⟨⟨u,y⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,s⟩ := List.cons_subset.mp sub
    obtain ⟨A,c,t0,r,a,d⟩ := ih o s
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : val g ∈ stage F
    · have z : ¬removed F ρ g := by simp [removed,n]
      refine ⟨A,c,t0,r,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact start e r n
        exact a _ z
      rw [if_neg z,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c1,h,k,z⟩ := q.step p e c r m n (a _ u) (a _ y)
    refine ⟨Q,c1,t0.trans h.base,fun _ t _ l => h.base (r _ t _ l),?_,?_⟩
    · intro x f;rcases List.mem_cons.mp f with rfl|f
      · exact k
      exact fun _ t l => (a _ f _ t l).more h
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at z ⊢ <;> omega

theorem Scheme.allocate (p : Valid F) (e : Edit F ρ) (q : Scheme F ρ R)
    (b : Build F P) (v : Installed F P R) :
    ∃ Q, Build F Q ∧ (∀ x ∈ wires F, Stored F Q ρ R x) ∧
      Bundle.totalCost Q + savings F ρ + kept F ≤ Bundle.totalCost P + F.length := by
  obtain ⟨Q,c,_,k,z⟩ := q.allocateMore p e b v
  exact ⟨Q,c,k,z⟩
end SpanX

end
end MC.Cut.Strip.Fold
