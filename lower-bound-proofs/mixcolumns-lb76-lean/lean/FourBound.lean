import PairNet
namespace MC.PairRank
open MC.Short MC.Sharing MC.Mark MC.Innovations
set_option maxHeartbeats 7000000
set_option maxRecDepth 9000
attribute [local irreducible] MC.Innovations.lab MC.Mark.unary MC.Sharing.pairs slot
variable {f : Test} {a b c d x y z : Mask}

theorem noEq {u v : Mask} (n : ¬ edge u v) : u ≠ v := by
  rintro rfl;apply n;unfold edge;rw [show u ^^^ u = 0 by simp];exact (pairZero false).1

theorem disconnected (ac : ¬edge a c) (ad : ¬edge a d) (bc : ¬edge b c) (bd : ¬edge b d) :
    Cost 11 (Cover [a,b,c,d]) := by
  have u : Cost 1 (fun f => Tri f a b c ∧ Tri f a b d ∧ Tri f c d a ∧ Tri f c d b) := by
    by_cases h : a ^^^ b = c ∨ a ^^^ b = d
    · apply (anyThird a b).map
      intro f _ m
      refine ⟨m _,m _,?_,?_⟩
      · intro e;exfalso;rcases h with h|h
        · apply noEq bd;bv_decide
        apply noEq bc;bv_decide
      · intro e;exfalso;rcases h with h|h
        · apply noEq ad;bv_decide
        apply noEq ac;bv_decide
    exact (anyThird c d).map fun _ _ m =>
      ⟨fun x => (h (.inl x)).elim,fun x => (h (.inr x)).elim,m _,m _⟩
  apply (((usual a b).and (usual c d)).and u).map
  intro f add h
  obtain ⟨⟨p,q⟩,r,s,t,i⟩ := h
  exact complete add p q ⟨emptySide (not_or.mpr ⟨ac,bc⟩),emptySide (not_or.mpr ⟨ad,bd⟩),t,i⟩ r s

theorem smaller {L K : Word} (h : Cost 11 (Cover L)) (m : K ⊆ L) : Cost 11 (Cover K) :=
  h.map fun _ _ p => ⟨fun _ i => p.1 _ (m i),
    fun _ i _ j => p.2.1 _ (m i) _ (m j),fun _ i _ j _ k => p.2.2 _ (m i) _ (m j) _ (m k)⟩

theorem enough (a b c d : Mask) : Cost 11 (Cover [a,b,c,d]) := by
  by_cases u : edge a c
  · apply smaller (joined u b d);simp
  by_cases v : edge a d
  · apply smaller (joined v b c);simp
  by_cases w : edge b c
  · apply smaller (joined w a d);simp
  by_cases t : edge b d
  · apply smaller (joined t a c);simp
  exact disconnected u v w t

theorem padded {S : Word} (n : S.length ≤ 4) : Cost 11 (Cover S) := by
  match S with
  | [] => exact smaller (enough 0 0 0 0) (by simp)
  | [a] => exact smaller (enough a 0 0 0) (by simp)
  | [a,b] => exact smaller (enough a b 0 0) (by simp)
  | [a,b,c] => exact smaller (enough a b c 0) (by simp)
  | [a,b,c,d] => exact enough a b c d
  | _::_::_::_::_::_ => simp at n

def readSlot (f : Test) (x : Mask) := if oddMask x then f (Label x) else f (slot x)
def Valid (S : Word) (f : Test) (x : Mask) (b : Bool) :=
    (x ∈ pairs (core false) ∧ b = f (Label x)) ∨ (x ∈ S ∧ b = f (slot x))
theorem readBlock {S : Word} (ev : ∀ x ∈ S, oddMask x = false) (ad : Additive f) {b : Bool}
    (p : Block (core false) S (readSlot f) x b) : Valid S f x b := by
  cases p with
  | empty => exact .inl ⟨(pairZero false).1,by rw [Label,(pairZero false).2,addZero ad]⟩
  | slot m => exact .inr ⟨m,by rw [readSlot,if_neg (by simp [ev _ m])]⟩
  | pair u v =>
    exact .inl ⟨in_pairs u v,by
      rw [readSlot,readSlot,if_pos (boundary_odd _ _ u),if_pos (boundary_odd _ _ v),
          Label,Label,Label,((facts false).2.2.2.2 _ u).1 _ v,ad]⟩

theorem validLaw {S : Word} (ad : Additive f) (p : Cover S f) {i j k : Bool}
    (a : Valid S f x i) (b : Valid S f y j) (c : Valid S f z k)
    (e : x ^^^ y = z) : (i ^^ j) = k := by
  have r := Mark.flip _ _ _ e
  have t := Mark.flip _ _ _ ((BitVec.xor_comm y x).trans e)
  rcases a with ⟨u,rfl⟩|⟨u,rfl⟩ <;> rcases b with ⟨v,rfl⟩|⟨v,rfl⟩ <;>
    rcases c with ⟨w,rfl⟩|⟨w,rfl⟩
  · rw [← ad,Label,Label,Label,pair_law u v w e]
  · exact (readOne ad (p.1 _ w) u v e).symm
  · rw [readOne ad (p.1 _ v) u w r,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  · have l := readEdge ad (show edge y z from by unfold edge; rwa [t]) (p.2.1 _ v _ w)
    rw [t] at l
    rw [← l,Bool.xor_comm _ (f (slot y)),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  · rw [readOne ad (p.1 _ u) v w t,Bool.xor_comm _ (f (Label y)),← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  · have l := readEdge ad (show edge x z from by unfold edge; rwa [r]) (p.2.1 _ u _ w)
    rw [r] at l;rw [← l,← Bool.xor_assoc,Bool.xor_self,Bool.false_xor]
  · have l := readEdge ad (show edge x y from by unfold edge; rwa [e]) (p.2.1 _ u _ v)
    rwa [e] at l
  exact p.2.2 _ u _ v _ w e

theorem five {S : Word} (h : ShortSystem false S) : 5 ≤ S.length := by
  by_cases l : S.length ≤ 4
  · obtain ⟨U,k,q⟩ := padded l
    have s := dotRank false U (by
      intro f ad z v m
      have a : Agrees (core false) S (readSlot f) := by
        intro _ _ _ _ _ _ i j k e
        exact validLaw ad (q _ ad z) (readBlock h.1 ad i) (readBlock h.1 ad j) (readBlock h.1 ad k) e
      have zi : Short.Zero (readSlot f) inputs := by
        intro x hx;rw [readSlot,if_pos (boundary_odd false _ (List.mem_append.mpr (.inl hx))),
          Label,(facts false).1 _ hx,addZero ad]
      have g := (facts false).2.1 _ m
      have b := h.2 _ a zi v (List.mem_append.mpr (.inl g.1))
      rwa [readSlot,if_pos g.2,Label] at b)
    change 12 ≤ U.length at s
    omega
  omega

theorem spent {gs : List Gate} (w : wellFormed gs) (o : core false ⊆ wires gs) :
    5 ≤ spend false gs := by
  obtain ⟨S,l,h⟩ := circuit_cover w o
  exact Nat.le_trans (five h) l
#print axioms MC.PairRank.five
#print axioms MC.PairRank.spent
end MC.PairRank
