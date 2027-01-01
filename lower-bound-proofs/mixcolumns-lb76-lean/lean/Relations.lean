import BoundaryFacts

namespace MC.FourTerm
open MC.Short MC.Sharing
set_option maxHeartbeats 3000000

def Pass (f : Test) (D : List Word) := ∀ t ∈ D, parity f t = false
def One (x a b c : Mask) (f : Test) :=
  x ^^^ a = b ^^^ c → (f x ^^ f a) = (f b ^^ f c)

variable {x y a b c : Mask} {f : Test} {S Y : Word}

theorem exchange (x a b c : Mask) (h : x ^^^ a = b ^^^ c) :
    x ^^^ b = a ^^^ c := by
  calc
    x ^^^ b = x ^^^ a ^^^ (a ^^^ b) := by
      rw [← BitVec.xor_assoc,BitVec.xor_assoc x a a,BitVec.xor_self,BitVec.xor_zero]
    _ = a ^^^ c := by
      rw [h,BitVec.xor_comm b c,BitVec.xor_comm a b,
        BitVec.xor_assoc,← BitVec.xor_assoc b b a,BitVec.xor_self,BitVec.zero_xor,
        BitVec.xor_comm]

theorem ux (x a b c : Mask) (h : x ^^^ a = b ^^^ c) :
    x = a ^^^ b ^^^ c := by
  rw [BitVec.xor_assoc,← h,BitVec.xor_comm x a,← BitVec.xor_assoc,BitVec.xor_self,BitVec.zero_xor]

theorem One.rot (p : One x b a c f) : One x a b c f := by
  intro h
  have q := p (exchange _ _ _ _ h)
  revert q
  generalize f x = i;generalize f a = j;generalize f b = k;generalize f c = l
  cases i <;> cases j <;> cases k <;> cases l <;> decide

theorem One.flip (p : One x a c b f) : One x a b c f := by
  intro h
  rw [Bool.xor_comm (f b) (f c)]
  apply p
  rwa [BitVec.xor_comm c b]

theorem One.sym (p : One b c x a f) : One x a b c f := fun h => (p h.symm).symm

theorem One.left (p : One a x b c f) : One x a b c f := by
  intro h
  rw [Bool.xor_comm (f x) (f a)]
  apply p
  rwa [BitVec.xor_comm a x]

theorem repeated (f : Test) (x b c : Mask) : One x x b c f := by
  intro h
  have t := exchange _ _ _ _ h
  have e := (BitVec.xor_right_inj _).mp t
  simp [e]

theorem baseRule (f : Test) : Rule B f := by
  intro x hx a ha b hb c hc
  change One x a b c f
  by_cases ab : a = b
  · subst b; exact (repeated f _ _ _).sym.rot.flip
  by_cases ac : a = c
  · subst c; exact (repeated f _ _ _).sym.rot
  by_cases bc : b = c
  · subst c; exact (repeated f _ _ _).sym
  intro e
  exact ((base3 ha hb hc ab ac bc).1 (ux _ _ _ _ e ▸ hx)).elim

theorem extend (old : Rule S f)
    (next : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, One x a b c f) : Rule (x::S) f := by
  have step (a) (ha : a ∈ x::S) (b) (hb : b ∈ x::S) (c) (hc : c ∈ x::S) :
      One x a b c f := by
    rcases List.mem_cons.mp ha with rfl | h
    · exact repeated _ _ _ _
    rcases List.mem_cons.mp hb with rfl | k
    · exact (repeated _ _ _ _).rot
    rcases List.mem_cons.mp hc with rfl | l
    · exact (repeated _ _ _ _).rot.flip
    exact next a h b k c l
  intro u hu v hv w hw z hz
  rcases List.mem_cons.mp hu with rfl | a
  · exact step _ hv _ hw _ hz
  rcases List.mem_cons.mp hv with rfl | b
  · exact (step _ hu _ hw _ hz).left
  rcases List.mem_cons.mp hw with rfl | c
  · exact (step _ hz _ hu _ hv).sym
  rcases List.mem_cons.mp hz with rfl | d
  · exact (step _ hw _ hu _ hv).left.sym
  exact old _ a _ b _ c _ d

theorem fromParity (p : parity f [x,a,b,c] = false) : (f x ^^ f a) = (f b ^^ f c) := by
  simp only [parity,List.foldr_cons,List.foldr_nil,Bool.xor_false] at p
  revert p
  generalize f x = i;generalize f a = j;generalize f b = k;generalize f c = l
  cases i <;> cases j <;> cases k <;> cases l <;> decide

def singles (x : Mask) := (bucket x).map (x :: ·)

theorem single (p : Pass f (singles x)) (ha : a ∈ B) (hb : b ∈ B) (hc : c ∈ B) :
    One x a b c f := by
  by_cases ab : a = b
  · subst b; exact (repeated f _ _ _).sym.rot.flip
  by_cases ac : a = c
  · subst c; exact (repeated f _ _ _).sym.rot
  by_cases bc : b = c
  · subst c; exact (repeated f _ _ _).sym
  intro e
  obtain ⟨t,mt,perm⟩ := (base3 ha hb hc ab ac bc).2
  rw [← ux _ _ _ _ e] at mt
  apply fromParity
  rw [parity_perm (perm.cons x)]
  exact p _ (List.mem_map.mpr ⟨t,mt,rfl⟩)

def Covers (x : Mask) (S Y : Word) (f : Test) :=
  ∀ y ∈ Y, ∀ a ∈ S, ∀ b ∈ S, One x y a b f

theorem choosePairs (x : Mask) (S Y : Word) : ∃ D : List Word, D.length ≤ Y.length ∧
    ∀ f, Rule S f → Pass f D → Covers x S Y f := by
  induction Y with
  | nil => exact ⟨[],Nat.le_refl _,by simp [Covers]⟩
  | cons y Y ih =>
    obtain ⟨D,n,p⟩ := ih
    by_cases e : ∃ a ∈ S, ∃ b ∈ S, x ^^^ y = a ^^^ b
    · obtain ⟨a,ha,b,hb,h⟩ := e
      refine ⟨[x,y,a,b]::D,Nat.succ_le_succ n,?_⟩
      intro f r ok u hu c hc d hd eq
      rcases List.mem_cons.mp hu with rfl|m
      · exact (fromParity (ok _ List.mem_cons_self)).trans
          (r _ ha _ hb _ hc _ hd (h.symm.trans eq))
      · exact p f r (fun _ k => ok _ (List.mem_cons_of_mem _ k)) _ m _ hc _ hd eq
    · refine ⟨D,by simp;omega,?_⟩
      intro f r ok u hu c hc d hd eq
      rcases List.mem_cons.mp hu with rfl|m
      · exact (e ⟨c,hc,d,hd,eq⟩).elim
      · exact p f r ok _ m _ hc _ hd eq

end MC.FourTerm
