import TwoKinds
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M : Mask} {a b c : Gate}

theorem TwoKinds.ports (q : TwoKinds F B M a b c) (p : Least F) (w : Window B M)
    (er : erased F B M = []) : ∀ y, port F B y → y &&& M = y := by
  have coarse (x) (v : port F B x) (b1 : x &&& M ≠ x) :
      x = val a ∨ x = val b ∨ x = val c := by
    obtain ⟨src,g,m,l⟩ := v
    have n : Core.live F M g := by
      apply Classical.byContradiction;intro no
      have y : g ∈ erased F B M := List.mem_filter.mpr ⟨m,by simp [no]⟩
      rw [er] at y;contradiction
    obtain ⟨x1,x2,_⟩ := of_decide_eq_true n
    have u : x &&& M ≠ 0 := by rcases l with rfl|rfl;exact x1;exact x2
    have q0 : x ∉ 0 :: stage F := fun j => b1 ((stageProject p.valid w j).resolve_left u)
    obtain ⟨i,im,rfl,z⟩ := sharedSource p B x src ⟨g,m,l⟩ q0
    rcases q.cover (mix im z u b1) with rfl|rfl|rfl <;> simp
  have nn : ¬port F B (val c) := by
    intro v
    let V := fun y : Mask => y &&& ~~~M = 0 ∨ y &&& ~~~M = ext M a
    have b1 (z) (f : z &&& M = z) : V z := .inl (by bv_decide)
    have nv : V (val c) := by
      apply sourceClosed (V:=V) (.inl (by simp)) _ ⟨p.valid.ok,p.shortest⟩ v
      · intro y m e
        by_cases z : y &&& M = y
        · exact b1 y z
        rcases coarse _ m z with rfl|rfl|u
        · exact .inr rfl
        · exact .inr q.eq.symm
        exact (e u).elim
      · exact fun y k => b1 y (w.outputs _ k)
      intro y z f g
      unfold V at *; bv_decide
    exact q.diff (nv.resolve_left (mx q.mc).2.2.2).symm
  intro y v
  apply Classical.byContradiction;intro bad
  obtain ⟨t,mt,yt⟩ := missingBit bad
  obtain ⟨z,h,zt,k⟩ := toggleBlocker ⟨p.valid.ok,p.shortest⟩ w v t mt yt
  have cover (x) (v : port F B x) (xt : (x : Mask).getLsbD t = true) :
      x = val a ∨ x = val b := by
    have o : x &&& M ≠ x := by
      intro u;have := congrArg (fun x : Mask => x.getLsbD t) u
      simp [xt,mt] at this
    exact (coarse _ v o).imp_right (fun j => j.resolve_right (fun e => nn (e ▸ v)))
  have d := q.source
  apply k
  rcases cover z h zt with i|i <;> rcases cover y v yt with j|j <;> rw [i,j]
  · simp [free]
  · exact d
  · rw [BitVec.xor_comm];exact d
  simp [free]

theorem noTwoKinds (p : Timely F) (w : Window B M)
    (reach : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x)
    (q : TwoKinds F B M a b c) : False := by
  obtain ⟨er,g0,u0⟩ := q.eraseEmpty p.toLeast w reach n bad
  have all := propagate (D:=fun x => x &&& M = x) ⟨p.valid.ok,p.shortest⟩ B
    (q.ports p.toLeast w er) (by intro a b s t;bv_decide)
  obtain ⟨i,r,b,f,t,l⟩ := reach
  have run (z) (d : Leads F x z) (e : path F i z)
      (u : z ∈ stage F ∨ z &&& M = z) : x ∈ stage F ∨ x &&& M = x := by
    induction d with
    | here => exact u
    | @via y g l m a ih =>
      apply ih (Routes.pathParent m a e)
      by_cases v : val g ∈ stage F
      · obtain ⟨j,k⟩ := (stageInfo p.valid.fr).2.2.2.1 _ m v
        left;rcases a with rfl|rfl
        · exact j
        exact k
      have step : g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 := by
        by_cases z : reaches F (complement B) (val g)
        · exact uniqueClosed p w u0 m
            (acrossIff.mpr ⟨v,⟨i,r,b,e⟩,z⟩) (u.resolve_left v)
        have h : g ∈ remnant F B := List.mem_filter.mpr ⟨m,by
          change (!decide (val g ∈ stage F ∨ reaches F (complement B) (val g))) = true
          simp [v,z]⟩
        exact all _ h
      right;rcases a with rfl|rfl
      · exact step.1
      exact step.2
  exact bad ((run f l ⟨f,t,.here⟩ (.inr (w.outputs _ ⟨i,r,b,t⟩))).resolve_left n)

/-- Whenever contamination is witnessed by at most three mixed crossing
    gates, all of them must carry the same exterior part. -/
theorem uniformThree (p : Timely F) (w : Window B M)
    (cap : (carriers F B M).length ≤ 3)
    (reach : reaches F B x) (n : x ∉ stage F) (bad : x &&& M ≠ x) :
    ∃ t : Mask, t ≠ 0 ∧ ∀ g ∈ carriers F B M, ext M g = t := by
  obtain ⟨a,l,b,r,d,e,f⟩ := threeMustRepeat p w cap reach n bad
  refine ⟨ext M a,(mx l).2.2.2,?_⟩
  intro c m
  apply Classical.byContradiction;intro v
  exact noTwoKinds p w reach n bad ⟨cap,l,r,m,d,e,Ne.symm v,freePair p.valid r f⟩

theorem uniformStripe (p : Timely F) (s : i ∈ positions)
    (off : ∀ z, target B z → z &&& stripe i = 0)
    (reach : reaches F B x) (n : x ∉ stage F) (hit : x &&& stripe i ≠ 0)
    (cap : (carriers F B (~~~stripe i)).length ≤ 3) :
    ∃ t : Mask, t ≠ 0 ∧ ∀ g ∈ carriers F B (~~~stripe i), val g &&& stripe i = t := by
  obtain ⟨t,z,h⟩ := uniformThree p (omitStripe s off) cap reach n (fun v => hit (by bv_decide))
  exact ⟨t,z,fun g m => by have := h g m;unfold ext at this;bv_decide⟩
#print axioms uniformThree
#print axioms uniformStripe
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
