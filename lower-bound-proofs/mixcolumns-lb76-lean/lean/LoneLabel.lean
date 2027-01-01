import OneRelation
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {I : Word} {a b : Gate}

structure Pays (F : List Gate) (B : Nat → Bool) (M : Mask) (g : Gate) : Prop where
  mem : g ∈ F
  acrossCut : across F whole B g
  changed : mustPay M g
  result : val g &&& M ≠ 0

theorem Pays.pivot (p : Valid F) (w : Window B M) (q : Pays F B M g)
    (x : val a ∈ eqn g)
    (rest : ∀ j ∈ carriers F B M, val j ∈ eqn g → j ≠ a → ext M j ∈ sums I) :
    ext M a ∈ sums I := by
  have t (z : Mask) (n : z ∈ eqn g) (u : z ≠ val a) : z &&& ~~~M ∈ sums I := by
    by_cases h : z &&& ~~~M = 0
    · rw [h];exact Innovations.zero _
    obtain ⟨j,v,rfl⟩ := paymentWire p w q.mem q.acrossCut q.changed q.result n h
    exact rest _ v n (fun r => u (congrArg val r))
  have join (z t' : Mask) (i : z ∈ eqn g) (j : t' ∈ eqn g) (q : z ≠ val a)
      (r : t' ≠ val a) (e : val a = z ^^^ t') : ext M a ∈ sums I := by
    rw [show ext M a = (z &&& ~~~M) ^^^ (t' &&& ~~~M) by unfold ext;bv_decide]
    exact Innovations.add (t _ i q) (t _ j r)
  obtain ⟨i,j,_⟩ := of_decide_eq_true q.changed
  have l := q.result
  simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at x
  rcases x with u|u|u
  · apply join g.2 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  · apply join g.1 (val g) (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide
  apply join g.1 g.2 (by simp [eqn]) (by simp [eqn]) <;> unfold val at * <;> bv_decide

def without (M : Mask) (L : List Gate) (a : Gate) := (L.filter fun k => k != a).map (ext M)

theorem absentLabel (basis : (sums (L.map (ext M))).Nodup) (ma : a ∈ L) :
    ext M a ∉ sums (without M L a) := by
  intro d
  have h := subLen basis (omitExterior (L:=L) (M:=M) (g:=a) d)
  rw [Innovations.sumsize, Innovations.sumsize,
    Nat.pow_le_pow_iff_right (by decide : 1 < 2), List.length_map,List.length_map] at h
  exact Nat.not_lt_of_ge h (List.length_filter_lt_length_iff_exists.mpr ⟨_,ma,by simp⟩)

theorem otherLabel (ma : a ∈ L) (d : a ≠ b) : ext M a ∈ sums (without M L b) :=
  MC.Reverse.memberSum (List.mem_map_of_mem (List.mem_filter.mpr ⟨ma,by simp [d]⟩))

def surplus (F : List Gate) (B : Nat → Bool) (M : Mask) (L : List Gate) :=
  (carriers F B M).filter (fun g => decide (g ∉ L))

theorem Pays.hasSurplus (p : Valid F) (w : Window B M) (q : Pays F B M g)
    (basis : (sums (L.map (ext M))).Nodup) :
    ∃ a ∈ surplus F B M L, val a ∈ eqn g := by
  apply Classical.byContradiction;intro no
  have all (j) (m : j ∈ carriers F B M) (r : val j ∈ eqn g) : j ∈ L :=
    Classical.byContradiction fun h => no ⟨j,List.mem_filter.mpr ⟨m,decide_eq_true h⟩,r⟩
  obtain ⟨a,t,_,_,z⟩ := paymentPair p w q.mem q.acrossCut q.changed q.result
  have i : val a ∈ eqn g := (of_decide_eq_true z).2.1
  exact absentLabel basis (all _ t i) (q.pivot p w i (fun j m r => otherLabel (all j m r)))

def LoneLabel (F : List Gate) (B : Nat → Bool) (M : Mask) (L : List Gate) (g a : Gate) :=
  val a ∈ eqn g ∧ ∀ j ∈ carriers F B M, val j ∈ eqn g → j ∈ L ∨ j = a

theorem loneUnique (p : Valid F) (w : Window B M) (basis : (sums (L.map (ext M))).Nodup)
    (q : Pays F B M g) (r : Pays F B M h) (l : LoneLabel F B M L g a)
    (v : LoneLabel F B M L h a) : g = h := by
  apply Classical.byContradiction;intro ne
  obtain ⟨b,t,x,y⟩ := privatePivot p w q.mem q.acrossCut q.changed q.result r.mem ne
  have ba : b ≠ a := fun e => y (e.symm ▸ v.1)
  have A : ext M a ∈ sums (without M L b) := by
    apply r.pivot p w v.1
    intro j i k d
    exact otherLabel ((v.2 _ i k).resolve_right d) (fun e => y (e ▸ k))
  apply absentLabel basis ((l.2 b t x).resolve_right ba)
  apply q.pivot p w x
  intro j i k d
  rcases l.2 _ i k with m|m
  · exact otherLabel m d
  rw [m];exact A

end Spill
#print axioms Spill.loneUnique
end
end MC.Cut.Strip.Fold.Triad.Core
