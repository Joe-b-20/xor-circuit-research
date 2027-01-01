import Saturate
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {a b c : Gate}

private theorem chronology (wf : wellFormed F) (fr : Fresh F) :
    F.Pairwise (fun a b => a ≠ b ∧ ¬Child a b) := by
  induction F with
  | nil => simp
  | cons h F ih =>
    have k := (wf_cons.mp wf).2
    refine List.pairwise_cons.mpr ⟨?_,ih k fr.2⟩
    intro g m
    have a := allWires k m (by simp [eqn] : g.1 ∈ eqn g)
    have b := allWires k m (by simp [eqn] : g.2 ∈ eqn g)
    have r := allWires k m (by simp [eqn] : val g ∈ eqn g)
    constructor
    · intro e
      exact fr.1 (e.symm ▸ r)
    rintro (e|e)
    · exact fr.1 (e.symm ▸ a)
    exact fr.1 (e.symm ▸ b)

private theorem firstThree (p : Valid F) (k : 3 ≤ (carriers F B M).length) :
    ∃ a ∈ carriers F B M, ∃ b ∈ carriers F B M, ∃ c ∈ carriers F B M,
      a ≠ b ∧ a ≠ c ∧ b ≠ c ∧
      (∀ j ∈ carriers F B M, ¬ Child j a) ∧
      (∀ j ∈ carriers F B M, j ≠ a → ¬ Child j b) ∧
      (∀ j ∈ carriers F B M, j ≠ a → j ≠ b → ¬ Child j c) := by
  have q : (carriers F B M).reverse.Pairwise (fun a b => b ≠ a ∧ ¬Child b a) :=
    List.pairwise_reverse.mpr (List.Pairwise.filter _ (chronology p.ok.1 p.fr))
  have n : 3 ≤ (carriers F B M).reverse.length := by simpa using k
  match h : (carriers F B M).reverse with
  | [] | [_] | [_,_] => simp [h] at n
  | a::b::c::R =>
    rw [h] at q
    obtain ⟨A,T⟩ := List.pairwise_cons.mp q
    obtain ⟨B',T⟩ := List.pairwise_cons.mp T
    have C := (List.pairwise_cons.mp T).1
    have mem (j) : j ∈ carriers F B M ↔ j ∈ a::b::c::R := by
      rw [←h,List.mem_reverse]
    have ma := (mem a).mpr (by simp)
    have mb := (mem b).mpr (by simp)
    have mc := (mem c).mpr (by simp)
    refine ⟨a,ma,b,mb,c,mc,Ne.symm (A b (by simp)).1,Ne.symm (A c (by simp)).1,
      Ne.symm (B' c (by simp)).1,?_,?_,?_⟩
    · intro j m
      rcases List.mem_cons.mp ((mem j).mp m) with rfl|l
      · exact irreflexive p (mx ma).1
      exact (A _ l).2
    · intro j m u
      have l := (List.mem_cons.mp ((mem j).mp m)).resolve_left u
      rcases List.mem_cons.mp l with rfl|s
      · exact irreflexive p (mx mb).1
      exact (B' _ s).2
    intro j m u v
    have l := (List.mem_cons.mp ((mem j).mp m)).resolve_left u
    have e := (List.mem_cons.mp l).resolve_left v
    rcases List.mem_cons.mp e with rfl|s
    · exact irreflexive p (mx mc).1
    exact (C _ s).2

private theorem differentRoots (p : Reduced F) (w : Window B M)
    (ma : a ∈ carriers F B M) (mb : b ∈ carriers F B M)
    (ra : ∀ j ∈ carriers F B M, ¬ Child j a) (rb : ∀ j ∈ carriers F B M, ¬ Child j b)
    (u : Linked F M a b) : False := by
  obtain ⟨eq,e⟩ := u
  obtain ⟨g,m,h⟩ := (e.resolve_left (rb a ma)).resolve_left (ra b mb)
  have da := rootPair p.valid w ma ra
  have db := rootPair p.valid w mb rb
  rw [eq] at da
  exact p.noTriangle _ (mx ma).1 _ (mx mb).1 _ m _ _ _ da db h

private theorem bothParents (p : Valid F) (ma : a ∈ carriers F B M)
    (mb : b ∈ carriers F B M) (mc : c ∈ carriers F B M)
    (ne : a ≠ b) (eq : ext M a = ext M b) (x : Child a c) (y : Child b c) : False := by
  have k := (mx mc).2.2.2
  have z : val a ≠ val b := fun e => ne (sameGate p.fr (mx mb).1 (mx ma).1 e)
  unfold ext at eq k
  unfold Child at x y
  unfold val at *
  bv_decide

theorem noSaturation (p : Reduced F) (w : Window B M)
    (n : 3 ≤ (carriers F B M).length) :
    (altered F B M).length < (edges (carriers F B M)).length := by
  apply Nat.lt_of_not_ge;intro full
  obtain ⟨a,ma,b,mb,c,mc,ab,ac,bc,ra,rb,rc⟩ := firstThree p.valid n
  have h := saturationLinks p.valid w full ma mb ab
  have i := saturationLinks p.valid w full ma mc ac
  have j := saturationLinks p.valid w full mb mc bc
  have da : Child a b := by
    apply Classical.byContradiction;intro z
    apply differentRoots p w ma mb ra _ h
    intro u m
    by_cases s : u = a
    · subst u;exact z
    exact rb _ m s
  have pa : EitherGate b (val a) (val b ^^^ val a) := childPair da
  by_cases db : Child a c
  · have u := bothParents p.valid ma mb mc ab h.1 db
    obtain ⟨g,m,gq⟩ := (j.2.resolve_left u).resolve_left (rb c mc (Ne.symm ac))
    have pc : EitherGate c (val a) (val c ^^^ val a) := childPair db
    exact p.noTriangle _ (mx mb).1 _ (mx mc).1 _ m _ _ _ pa.swap pc.swap gq
  obtain ⟨g,m,gq⟩ := (i.2.resolve_left db).resolve_left (ra c mc)
  by_cases dc : Child b c
  · have pc : EitherGate c (val b) (val c ^^^ val b) := childPair dc
    exact p.noUndo _ (mx mb).1 _ (mx mc).1 _ m _ _ _ pa.swap pc gq.swap
  apply differentRoots p w ma mc ra _ i
  intro u s
  by_cases d : u = a
  · subst u;exact db
  by_cases l : u = b
  · subst u;exact dc
  exact rc _ s d l

theorem alteredTwo (p : Reduced F) (w : Window B M) (n : (carriers F B M).length = 3) :
    (altered F B M).length ≤ 2 := by
  have z := noSaturation p w (by omega)
  have k := edgeLength (carriers F B M)
  rw [n] at k;omega

end Spill
#print axioms Spill.noSaturation
#print axioms Spill.alteredTwo
end
end MC.Cut.Strip.Fold.Triad.Core
