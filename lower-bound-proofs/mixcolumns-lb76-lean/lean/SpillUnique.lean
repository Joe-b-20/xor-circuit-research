import SpillRepeat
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

def uniquePayment (F : List Gate) (B : Nat → Bool) (M : Mask) (a : Gate) :=
  ∀ g ∈ F, across F whole B g → mustPay M g → val g &&& M ≠ 0 → g = a

def Origin (F : List Gate) (M : Mask) (a : Gate) (x : Mask) :=
  x &&& M = 0 ∨ Leads F (x &&& M) x ∨
    (stamp F (val a) ≤ stamp F x ∧ ∃ y z, y ^^^ z = x &&& M ∧
      Leads F y x ∧ Leads F z x ∧ stamp F y < stamp F x ∧ stamp F z < stamp F x)

theorem passOrigin (p : Valid F) (m : g ∈ F) (e : x = g.1 ∨ x = g.2)
    (h : Origin F M a x) (t : val g &&& M = x &&& M) : Origin F M a (val g) := by
  have o := stampEarly p.ok.1 p.fr m
  have s : stamp F x < stamp F (val g) := by rcases e with rfl|rfl;exact o.1;exact o.2
  unfold Origin;rw [t]
  rcases h with q|q|⟨l,u,v,f,d,k,i,j⟩
  · exact .inl q
  · exact .inr (.inl (.via q m e))
  exact .inr (.inr ⟨by omega,u,v,f,.via d m e,.via k m e,by omega,by omega⟩)

theorem preimage (h : Origin F M a x) (t : stamp F x < stamp F (val a))
    (u : x &&& M ≠ 0) : Leads F (x &&& M) x :=
  (h.resolve_left u).resolve_right (fun e => Nat.not_le.mpr t e.1)

theorem crossingOrigin (p : Valid F) (w : Window B M) (s : uniquePayment F B M a)
    (m : x ∈ wires F) (l : reaches F B x) (r : reaches F (complement B) x) : Origin F M a x := by
  let P := fun y => reaches F B y → reaches F (complement B) y → Origin F M a y
  have sc (y) (m : y ∈ stage F) : P y := by
    intro _ _
    rcases stageProject p w (List.mem_cons_of_mem 0 m) with h|h
    · exact .inl h
    right;left;rw [h];exact .here
  suffices P x from this l r
  apply ancestors (P:=P) p.ok.1 (fun y u _ => sc y ((stageInfo p.fr).1 u)) _ m
  intro g u ih jh
  by_cases j : val g ∈ stage F
  · exact sc _ j
  intro l r
  have L := ih (follow u l).1 (follow u r).1
  have R := jh (follow u l).2 (follow u r).2
  by_cases z0 : val g &&& M = 0
  · exact .inl z0
  by_cases f : val g &&& M = val g
  · right;left;rw [f];exact .here
  by_cases d : g.1 &&& M = 0
  · exact passOrigin p u (.inr rfl) R (by unfold val;bv_decide)
  by_cases t : g.2 &&& M = 0
  · exact passOrigin p u (.inl rfl) L (by unfold val;bv_decide)
  have o : mustPay M g := decide_eq_true ⟨d,t,by unfold val at f;bv_decide⟩
  have eq := s g u (acrossIff.mpr ⟨j,l,r⟩) o z0
  subst g
  have z := stampEarly p.ok.1 p.fr u
  have A := preimage L z.1 d
  have C := preimage R z.2 t
  exact .inr (.inr ⟨Nat.le_refl _,_,_,by unfold val;bv_decide,.via A u (.inl rfl),
    .via C u (.inr rfl),Nat.lt_of_le_of_lt (stampLeads p A) z.1,
    Nat.lt_of_le_of_lt (stampLeads p C) z.2⟩)

theorem noRestore (p : Timely F) (m : g ∈ F) (e : x = g.1 ∨ x = g.2)
    (h : Origin F M a x) (u : val g ≠ 0) (t : val g = x &&& M) : False := by
  have o := stampEarly p.valid.ok.1 p.valid.fr m
  have s : stamp F x < stamp F (val g) := by rcases e with rfl|rfl;exact o.1;exact o.2
  rcases h with q|q|⟨_,y,z,f,d,k,i,j⟩
  · exact u (t.trans q)
  · rw [←t] at q;exact Nat.not_le.mpr s (stampLeads p.valid q)
  apply noEarlier (h:=(y,z)) p m (f.trans t.symm)
  · rcases e with rfl|rfl
    · exact ⟨.inl d,.inl k⟩
    exact ⟨.inr d,.inr k⟩
  change max (stamp F y) (stamp F z) < max (stamp F g.1) (stamp F g.2)
  rcases e with rfl|rfl <;> omega

theorem strictStamp (p : Valid F) (l : Leads F x y) (e : x ≠ y) : stamp F x < stamp F y := by
  obtain ⟨g,m,t,s⟩ := Lens.childPath l e
  have q := stampEarly p.ok.1 p.fr m
  have h := stampLeads p s
  rcases t with rfl|rfl <;> omega

theorem uniqueClosed (p : Timely F) (w : Window B M) (s : uniquePayment F B M a)
    (m : g ∈ F) (c : across F whole B g) (t : val g &&& M = val g) :
    g.1 &&& M = g.1 ∧ g.2 &&& M = g.2 := by
  obtain ⟨_,l,r⟩ := acrossIff.mp c
  have L := crossingOrigin p.valid w s (Flow.parents p.valid m).1 (follow m l).1 (follow m r).1
  have R := crossingOrigin p.valid w s (Flow.parents p.valid m).2 (follow m l).2 (follow m r).2
  have nz := acrossNonzero p.valid c
  by_cases d : g.1 &&& M = g.1
  · exact ⟨d,by unfold val at t;bv_decide⟩
  have b : g.2 &&& M ≠ g.2 := by unfold val at t;bv_decide
  exfalso
  by_cases a1 : g.1 &&& M = 0
  · exact noRestore p m (.inr rfl) R nz (by unfold val at *;bv_decide)
  by_cases a2 : g.2 &&& M = 0
  · exact noRestore p m (.inl rfl) L nz (by unfold val at *;bv_decide)
  have o : mustPay M g := decide_eq_true ⟨a1,a2,.inl d⟩
  have eq := s g m c o (by rw [t];exact nz)
  subst g
  have z := stampEarly p.valid.ok.1 p.valid.fr m
  have A := preimage L z.1 a1
  have C := preimage R z.2 a2
  apply noEarlier (h:=(a.1 &&& M,a.2 &&& M)) p m _ ⟨.inl A,.inr C⟩
  · have i := strictStamp p.valid A d
    have j := strictStamp p.valid C b
    change max (stamp F (a.1 &&& M)) (stamp F (a.2 &&& M)) <
      max (stamp F a.1) (stamp F a.2)
    omega
  change a.1 &&& M ^^^ (a.2 &&& M) = val a
  unfold val at t ⊢;bv_decide
#print axioms uniqueClosed
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
