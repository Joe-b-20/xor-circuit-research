import JointImages
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Relation
open MC.Innovations (sums)
open Spill
variable {S : List Gate} {a b : Gate}
variable {M N : Mask} {I : Word}

/-- Any family of XOR equations with three nonzero wires can be priced by
    any bit mask, provided every participating exterior value is in S. -/
structure Marked (F S : List Gate) (M : Mask) (g : Gate) : Prop where
  mem : g ∈ F
  nonzero : g.1 ≠ 0 ∧ g.2 ≠ 0 ∧ val g ≠ 0
  external : g.1 &&& ~~~M ≠ 0 ∨ g.2 &&& ~~~M ≠ 0
  covered : ∀ x ∈ eqn g, x &&& ~~~M ≠ 0 → ∃ a ∈ S, val a = x

theorem Marked.witness (q : Marked F S M g) :
    ∃ a ∈ S, ∃ b ∈ S, Spill.uses g (a,b) := by
  obtain ⟨i,j,l⟩ := q.nonzero
  have k := q.external
  have t (x y : Mask) (mx : x ∈ eqn g) (my : y ∈ eqn g)
      (ex : x &&& ~~~M ≠ 0) (ey : y &&& ~~~M ≠ 0) (n : x ≠ y) :
      ∃ a ∈ S, ∃ b ∈ S, Spill.uses g (a,b) := by
    obtain ⟨a,s,rfl⟩ := q.covered _ mx ex
    obtain ⟨b,z,rfl⟩ := q.covered _ my ey
    exact ⟨a,s,b,z,decide_eq_true ⟨fun r => n (congrArg val r),mx,my⟩⟩
  by_cases y : g.1 &&& ~~~M = 0
  · apply t g.2 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  by_cases z : g.2 &&& ~~~M = 0
  · apply t g.1 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  exact t _ _ (by simp [eqn]) (by simp [eqn]) y z (by unfold val at l;bv_decide)


theorem Marked.privateWire (p : Valid F) (sub : S ⊆ F) (q : Marked F S M g)
    (u : h ∈ F) (ne : g ≠ h) : ∃ a ∈ S, val a ∈ eqn g ∧ val a ∉ eqn h := by
  obtain ⟨a,ma,b,mb,j⟩ := q.witness
  obtain ⟨r,i,z⟩ := of_decide_eq_true j
  by_cases v : val a ∈ eqn h
  · refine ⟨b,mb,z,fun f => ?_⟩
    exact ne (pairUnique p q.mem u (sub ma) (sub mb) j (decide_eq_true ⟨r,v,f⟩))
  exact ⟨a,ma,i,v⟩

theorem Marked.pivot (q : Marked F S M g)
    (x : val a ∈ eqn g)
    (rest : ∀ j ∈ S, val j ∈ eqn g → j ≠ a → ext M j ∈ sums I) :
    ext M a ∈ sums I := by
  have t (z : Mask) (n : z ∈ eqn g) (u : z ≠ val a) : z &&& ~~~M ∈ sums I := by
    by_cases h : z &&& ~~~M = 0
    · rw [h];exact Innovations.zero _
    obtain ⟨j,v,rfl⟩ := q.covered _ n h
    exact rest _ v n (fun r => u (congrArg val r))
  have join (z t' : Mask) (i : z ∈ eqn g) (j : t' ∈ eqn g) (q : z ≠ val a)
      (r : t' ≠ val a) (e : val a = z ^^^ t') : ext M a ∈ sums I := by
    rw [show ext M a = (z &&& ~~~M) ^^^ (t' &&& ~~~M) by unfold ext;bv_decide]
    exact Innovations.add (t _ i q) (t _ j r)
  obtain ⟨i,j,l⟩ := q.nonzero
  simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at x
  rcases x with u|u|u
  · apply join g.2 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  · apply join g.1 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  apply join g.1 g.2 (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide

def rest (S : List Gate) (L : List Gate) :=
  (S).filter (fun g => decide (g ∉ L))

theorem Marked.hasSurplus (q : Marked F S M g)
    (basis : (sums (L.map (ext M))).Nodup) :
    ∃ a ∈ rest S L, val a ∈ eqn g := by
  apply Classical.byContradiction;intro no
  have all (j) (m : j ∈ S) (r : val j ∈ eqn g) : j ∈ L :=
    Classical.byContradiction fun h => no ⟨j,List.mem_filter.mpr ⟨m,decide_eq_true h⟩,r⟩
  obtain ⟨a,t,_,_,z⟩ := q.witness
  have i : val a ∈ eqn g := (of_decide_eq_true z).2.1
  exact absentLabel basis (all _ t i) (q.pivot i (fun j m r => otherLabel (all j m r)))

def Solo (S : List Gate) (L : List Gate) (g a : Gate) :=
  val a ∈ eqn g ∧ ∀ j ∈ S, val j ∈ eqn g → j ∈ L ∨ j = a

theorem soloUnique (p : Valid F) (sub : S ⊆ F) (basis : (sums (L.map (ext M))).Nodup)
    (q : Marked F S M g) (r : Marked F S M h) (l : Solo S L g a)
    (v : Solo S L h a) : g = h := by
  apply Classical.byContradiction;intro ne
  obtain ⟨b,t,x,y⟩ := q.privateWire p sub r.mem ne
  have ba : b ≠ a := fun e => y (e.symm ▸ v.1)
  have A : ext M a ∈ sums (without M L b) := by
    apply r.pivot v.1
    intro j i k d
    exact otherLabel ((v.2 _ i k).resolve_right d) (fun e => y (e ▸ k))
  apply absentLabel basis ((l.2 b t x).resolve_right ba)
  apply q.pivot x
  intro j i k d
  rcases l.2 _ i k with m|m
  · exact otherLabel m d
  rw [m];exact A

end Relation
end
end MC.Cut.Strip.Fold.Triad.Core
