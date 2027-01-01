import EraseCut
import Displace
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate}

def outsideStage (F : List Gate) (B : Nat → Bool) (M x : Mask) :=
  port F B x ∧ x ∈ 0 :: stage F ∧ x &&& M ≠ x

theorem erasedEq (cap : (erased F B M).length ≤ 1) (u : g ∈ erased F B M)
    (v : h ∈ erased F B M) : g = h := by
  apply Classical.byContradiction;intro n
  have d : 2 ≤ (erased F B M).length :=
    subLen (xs:=[g,h]) (by simp [n]) (by simp [u,v])
  omega

theorem erasedNonzero (p : Least F) (w : Window B M) (cap : (erased F B M).length ≤ 1)
    (q : g ∈ erased F B M) : val g &&& M ≠ 0 := by
  intro z
  have rm := (List.mem_filter.mp q).1
  obtain ⟨i,s,k,y,t,l⟩ := remnantReaches p rm
  have d : val g ≠ y := by
    intro e
    have hz := w.outputs _ ⟨i,s,k,t⟩
    rw [e,hz] at z
    exact (show (0:Mask) ∉ outputs by native_decide)
      (z ▸ (Zones.zoneSeeds _ s).2.2 t)
  obtain ⟨h,m,a,_⟩ := Lens.childPath l d
  have v : h ∈ remnant F B := by
    apply List.mem_filter.mpr
    refine ⟨m,?_⟩
    have no : ¬ wanted F (complement B) g := by
      have := (List.mem_filter.mp rm).2
      simpa [complement] using this
    suffices ¬ wanted F (complement B) h by simpa [complement] using this
    intro v
    apply no
    apply decide_eq_true
    rcases of_decide_eq_true v with j|j
    · obtain ⟨u,b⟩ := (stageInfo p.valid.fr).2.2.2.1 h m j
      left;rcases a with e|e <;> rw [e] <;> assumption
    obtain ⟨u,b⟩ := follow m j
    right;rcases a with e|e <;> rw [e] <;> assumption
  have e : h ∈ erased F B M := by
    apply List.mem_filter.mpr
    refine ⟨v,?_⟩
    rw [Bool.not_eq_true'];apply Bool.eq_false_iff.mpr
    intro e
    obtain ⟨l,r,_⟩ := of_decide_eq_true e
    rcases a with u|u <;> rw [u] at z <;> contradiction
  have t := erasedEq cap q e
  subst h
  have j := inputsNonzero p.valid.ok.1 p.valid.fr m
  unfold val at a;bv_decide

theorem erasedReader (p : Least F) (w : Window B M) (u : outsideStage F B M x) :
    ∃ g ∈ erased F B M, x = g.1 ∨ x = g.2 := by
  obtain ⟨⟨_,g,m,a⟩,v,n⟩ := u
  have z := (stageProject p.valid w v).resolve_right n
  refine ⟨g,List.mem_filter.mpr ⟨m,?_⟩,a⟩
  rw [Bool.not_eq_true'];apply Bool.eq_false_iff.mpr
  intro e
  obtain ⟨l,r,_⟩ := of_decide_eq_true e
  rcases a with rfl|rfl <;> contradiction

theorem uniqueOutside (p : Least F) (w : Window B M) (cap : (erased F B M).length ≤ 1)
    (u : outsideStage F B M x) (v : outsideStage F B M y) : x = y := by
  obtain ⟨g,m,a⟩ := erasedReader p w u
  obtain ⟨h,n,b⟩ := erasedReader p w v
  have r := erasedEq cap m n
  subst h
  have k := (stageProject p.valid w u.2.1).resolve_right u.2.2
  have d := (stageProject p.valid w v.2.1).resolve_right v.2.2
  have e := erasedNonzero p w cap m
  unfold val at e
  rcases a with a|a <;> rcases b with b|b <;> bv_decide

theorem acrossAltered (w : Window B M) (p : Valid F) (cap : bridges F B ≤ 3) :
    (altered F B M).length ≤ 2 := by
  have r := acrossRun p B
  let f := fun g => mustPay M g && live F M g
  have no (g) (u : g.1 ∈ stage F) (v : g.2 ∈ stage F) : ¬ f g :=
    fun t => inactiveStage p w u v (Bool.and_eq_true_iff.mp t).1
  unfold bridges at cap
  change ((F.filter (across F whole B)).filter f).length ≤ 2
  generalize F.filter (across F whole B) = H at cap r ⊢
  match H with
  | [c,b,a] =>
    have e := no a r.2.2.2.2.1 r.2.2.2.2.2.1
    rw [List.filter_cons,List.filter_cons,List.filter_cons,if_neg e]
    split <;> split <;> simp
  | _::_::_::_::_ => simp at cap
  | [] | [_] | [_,_] => exact Nat.le_trans (List.length_filter_le _ _) (by simp)

theorem smallLoss (p : Least F) (w : Window B M)
    (e : F.filter (across F whole B) = [c,b,a]) (d : TripleShape F M a b c) :
    (erased F B M).length ≤ 1 := by
  have u : a ∈ F.filter (across F whole B) := by simp [e]
  obtain ⟨r,⟨s,_⟩⟩ := acrossIff.mp (List.mem_filter.mp u).2
  have z := displace p w s r (by intro v;apply d.same.1;unfold exterior;rw [v];bv_decide)
  have q := acrossAltered w p.valid (show bridges F B ≤ 3 by simp [bridges,e])
  omega

theorem extClosed (p : Least F) (w : Window B M)
    (e : F.filter (across F whole B) = [c,b,a]) (d : TripleShape F M a b c)
    (v : outsideStage F B M x) : x = exterior M (val a) := by
  let D := fun z => EitherZero (exterior M (val a)) (exterior M z)
  have h : D x := by
    apply sourceClosed (p:=⟨p.valid.ok,p.shortest⟩) (a:=v.1)
    · exact .inl (by simp [exterior])
    · intro s t l r
      have u : exterior M (s ^^^ t) = exterior M s ^^^ exterior M t := by unfold exterior;bv_decide
      unfold D;rw [u];exact Flow.xorClosed l r
    · intro y m n
      by_cases f : y ∈ 0 :: stage F
      · by_cases u : y &&& M = y
        · exact .inl (by simp [exterior,u])
        exact (n (uniqueOutside p w (smallLoss p w e d) ⟨m,f,u⟩ v)).elim
      obtain ⟨g,h,rfl,o⟩ := sharedSource p B y m.1 m.2 f
      have j : g ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨h,o⟩
      simp only [List.mem_cons,List.not_mem_nil,or_false] at j
      right;rcases j with rfl|rfl|rfl
      · exact d.same.2.2
      · exact d.same.2.1
      rfl
    intro y m
    exact .inl (by simp [exterior,w.outputs _ m])
  have r := (stageProject p.valid w v.2.1).resolve_right v.2.2
  have nz : x ≠ 0 := by intro t;apply v.2.2;rw [r,t]
  have z : exterior M x = x := by unfold exterior;rw [r];bv_decide
  unfold D EitherZero at h;rw [z] at h
  exact h.resolve_left nz

#print axioms extClosed
end
end MC.Cut.Strip.Fold.Triad.Core
