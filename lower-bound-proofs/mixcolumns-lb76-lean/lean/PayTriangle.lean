import TwoPrivate
import NoDirect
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
variable {M : Mask} {I : Word} {a b c f : Gate}
theorem twoLinked (p : Valid F) (w : Window B M)
    (q : Pays F B M g) (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (ne : a ≠ b) (u : val a ∈ eqn g) (v : val b ∈ eqn g)
    (only : ∀ j ∈ carriers F B M, val j ∈ eqn g → j = a ∨ j = b) :
    Linked F M a b := by
  have t := q.mem
  have neq : val a ≠ val b := fun e => ne (sameGate p.fr (mx mb).1 (mx ma).1 e)
  have eq : ext M a = ext M b := by
    have k : ext M a ∈ sums [ext M b] := by
      apply q.pivot p w u
      intro j i x d
      rw [(only j i x).resolve_left d]
      exact MC.Reverse.memberSum List.mem_cons_self
    have z := (mx ma).2.2.2
    exact (show ext M a = 0 ∨ ext M a = ext M b by simpa [sums] using k).resolve_left z
  refine ⟨eq,?_⟩
  by_cases h : g = a
  · subst g
    exact .inr (.inl (by simpa [eqn,Child,Ne.symm neq] using v))
  by_cases j : g = b
  · subst g
    exact .inl (by simpa [eqn,Child,neq] using u)
  have r : val a ≠ val g := fun f => h (sameGate p.fr (mx ma).1 t f.symm)
  have s : val b ≠ val g := fun f => j (sameGate p.fr (mx mb).1 t f.symm)
  right;right;refine ⟨g,t,?_⟩
  simp [eqn,r,s] at u v
  unfold EitherGate
  grind

/-- If three payments share two dimensions of exterior dependence then
    every payment uses two of three mutually linked carriers. -/
structure LinkedTriple (F : List Gate) (B : Nat → Bool) (M : Mask) (a b c : Gate) : Prop where
  ma : a ∈ carriers F B M
  mb : b ∈ carriers F B M
  mc : c ∈ carriers F B M
  ab : a ≠ b
  ac : a ≠ c
  bc : b ≠ c
  i : Linked F M a b
  j : Linked F M a c
  k : Linked F M b c
  all : ∀ g, Pays F B M g → ∀ u ∈ carriers F B M, val u ∈ eqn g → u ∈ [a,b,c]

theorem paymentTriangle (p : Valid F) (w : Window B M)
    (nd : (sums I).Nodup) (s : I ⊆ sums ((carriers F B M).map (ext M)))
    (cap : (carriers F B M).length ≤ I.length + 2)
    (q : Pays F B M f) (r : Pays F B M g) (t : Pays F B M h)
    (fg : f ≠ g) (fh : f ≠ h) (gh : g ≠ h) :
    ∃ a b c, LinkedTriple F B M a b c := by
  obtain ⟨a,ma,af,nah⟩ := privatePivot p w q.mem q.acrossCut q.changed q.result t.mem fh
  obtain ⟨b,mb,bf,nbg⟩ := privatePivot p w q.mem q.acrossCut q.changed q.result r.mem fg
  obtain ⟨c,mc,cg,ncf⟩ := privatePivot p w r.mem r.acrossCut r.changed r.result q.mem (Ne.symm fg)
  have ag := (noPrivate p w nd s cap q r t gh ma af).resolve_right nah
  have bh := (noPrivate p w nd s cap q r t gh mb bf).resolve_left nbg
  have ch := (noPrivate p w nd s cap r q t fh mc cg).resolve_left ncf
  have ab : a ≠ b := fun u => nbg (u ▸ ag)
  have ac : a ≠ c := fun u => ncf (u ▸ af)
  have bc : b ≠ c := fun u => ncf (u ▸ bf)
  have i (x : Gate) (m : x ∈ carriers F B M) (v : val x ∈ eqn f) : x = a ∨ x = b :=
    (noPrivate p w nd s cap q r t gh m v).imp
      (fun k => onlyCommon p q r fg m ma v k af ag)
      (fun k => onlyCommon p q t fh m mb v k bf bh)
  have j (x : Gate) (m : x ∈ carriers F B M) (v : val x ∈ eqn g) : x = a ∨ x = c :=
    (noPrivate p w nd s cap r q t fh m v).imp
      (fun k => onlyCommon p r q (Ne.symm fg) m ma v k ag af)
      (fun k => onlyCommon p r t gh m mc v k cg ch)
  have k (x : Gate) (m : x ∈ carriers F B M) (v : val x ∈ eqn h) : x = b ∨ x = c :=
    (noPrivate p w nd s cap t q r fg m v).imp
      (fun k => onlyCommon p t q (Ne.symm fh) m mb v k bh bf)
      (fun k => onlyCommon p t r (Ne.symm gh) m mc v k ch cg)
  refine ⟨a,b,c,ma,mb,mc,ab,ac,bc,twoLinked p w q ma mb ab af bf i,
    twoLinked p w r ma mc ac ag cg j,twoLinked p w t mb mc bc bh ch k,?_⟩
  intro z pay u m v
  rcases noPrivate p w nd s cap pay q r fg m v with x|x
  · rcases i u m x with rfl|rfl <;> simp
  rcases j u m x with rfl|rfl <;> simp

end Spill
#print axioms Spill.paymentTriangle
end
end MC.Cut.Strip.Fold.Triad.Core
