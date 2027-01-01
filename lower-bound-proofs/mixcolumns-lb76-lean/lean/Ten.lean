import Pressure76

/-! The distance-12 projection on actual gate equations. -/
namespace MC.Ten
open MC.Short MC.Sharing MC.Reverse MC.Distance MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 2600000
set_option maxRecDepth 5500
variable {x y z c d : Mask} {i j k : Nat} {gs : List Gate} {L : Word}

def Shows (v a : Mask) (n : Nat) :=
  ∃ p q, mix p ^^^ q = v ∧ wt p + wt q ≤ n ∧ a = stamp p
def Near (v : Mask) (n : Nat) := ∃ a, Shows v a n
def shade (v : Mask) := if h : Near v 5 then h.choose else 0

theorem Shows.add (a : Shows x c i) (b : Shows y d j) : Shows (x ^^^ y) (c ^^^ d) (i+j) := by
  obtain ⟨p,q,rfl,u,rfl⟩ := a
  obtain ⟨r,s,rfl,v,rfl⟩ := b
  refine ⟨p ^^^ r,q ^^^ s,?_,?_,(stampAdd _ _).symm⟩
  · rw [mixAdd];ac_rfl
  have := sub p r
  have := sub q s
  omega

theorem Near.add (a : Near x i) (b : Near y j) : Near (x ^^^ y) (i+j) :=
  ⟨_,a.choose_spec.add b.choose_spec⟩

theorem Near.le (a : Near x i) (e : i ≤ j) : Near x j := by
  obtain ⟨v,p,q,u,w,t⟩ := a
  exact ⟨v,p,q,u,Nat.le_trans w e,t⟩

theorem unique (a : Shows x c i) (b : Shows x d j) (l : i+j < 12) : c = d := by
  have h := a.add b
  rw [BitVec.xor_self] at h
  obtain ⟨p,q,m,n,e⟩ := h
  rw [stamp,tiny m (by omega)] at e
  exact (BitVec.xor_right_inj _).mp (e.trans (show (0#32 <<< 1) = c ^^^ c by simp)) |>.symm

theorem seen (a : Shows x c i) (l : i ≤ 5) : shade x = c := by
  have h : Near x 5 := (show Near x i from ⟨c,a⟩).le l
  rw [shade,dif_pos h]
  exact unique h.choose_spec a (by omega)

theorem exactShade (a : Near x i) (l : i ≤ 5) : Shows x (shade x) i := by
  rw [seen a.choose_spec l];exact a.choose_spec

theorem smallLaw (a : Near x i) (b : Near y j) (g : Near z k)
    (u : i ≤ 5) (v : j ≤ 5) (w : k ≤ 5) (l : i+j+k < 12) (e : x ^^^ y = z) :
    shade x ^^^ shade y = shade z := by
  subst z
  exact unique ((exactShade a u).add (exactShade b v)) (exactShade g w) l

theorem atom (m : x ∈ core true) : Near x 1 := atoms.2.1 _ m

def chargeOf (g : Gate) := xx ((eqn g).map shade)

theorem quiet {g : Gate} (e : (eqn g).Perm [x,y,z]) (a : Near x i) (b : Near y j)
    (f : Near z k) (u : i ≤ 5) (v : j ≤ 5) (w : k ≤ 5) (l : i+j+k < 12) :
    chargeOf g = 0 := by
  have C := smallLaw b f a v w u (by omega) (eqn_xor e).symm
  rw [chargeOf,xx_perm (e.map shade)]
  simp only [xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,BitVec.xor_zero]
  rw [C,BitVec.xor_self];rfl

theorem rank (ok : Run true gs) (pay : ∀ g ∈ gs, chargeOf g ∈ sums L) : 3 ≤ L.length := by
  have flow (G : List Gate) (s : G ⊆ gs) (w : wellFormed G) :
      ∀ x ∈ wires G, shade x ∈ sums L := by
    induction G with
    | nil =>
      intro x i
      rw [seen (i:=1) (atoms.1 x i) (by decide)];exact zero _
    | cons g G ih =>
      obtain ⟨⟨a,b⟩,k⟩ := wf_cons.mp w
      obtain ⟨m,n⟩ := List.cons_subset.mp s
      specialize ih n k
      intro x i
      rcases List.mem_cons.mp i with rfl|i
      · have p := pay g m
        simp only [chargeOf,eqn,xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
          BitVec.xor_zero] at p
        have r := add (ih _ b) (add (ih _ a) p)
        rwa [← BitVec.xor_assoc (shade g.1) (shade g.1),BitVec.xor_self,BitVec.zero_xor,
          ← BitVec.xor_assoc (shade g.2) (shade g.2),BitVec.xor_self,BitVec.zero_xor] at r
      exact ih _ i
  let V : Word := [32,96,128]
  have k : sums V ⊆ sums L := by
    apply included
    intro v m
    obtain ⟨x,i,a⟩ := atoms.2.2 _ m
    rw [← seen (i:=1) a (by decide)]
    exact flow gs (List.Subset.refl _) ok.1 x (ok.2 i)
  have h := subLen (show (sums V).Nodup by decide +kernel) k
  rw [sumsize,sumsize] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

theorem pair (m : x ∈ listed true gs) : Near x 2 := by
  obtain ⟨a,ma,b,mb,rfl,_⟩ := listedRep m
  exact (atom ma).add (atom mb)

theorem oddThree (p : 0 < rCount true gs x) : Near x 3 := by
  obtain ⟨e,i⟩ := List.exists_mem_of_length_pos p
  obtain ⟨k,b,m,_,_,a⟩ := linkMem.mp i
  rw [eqn_xor a]
  exact (atom m).add (pair k)

theorem four (i : x ∈ engaged true gs (absent true gs)) : Near x 4 := by
  obtain ⟨h,m⟩ := List.exists_mem_of_ne_nil _ (of_decide_eq_true (List.mem_filter.mp i).2)
  obtain ⟨_,n,b,a,_,_,p⟩ := neighborOK m
  have k : x = b ^^^ h := by have := eqn_xor p;bv_decide
  rw [k]
  exact (atom a).add (oddThree (gs:=gs) (by omega))
end
#print axioms MC.Ten.rank
end MC.Ten
