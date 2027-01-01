import Model

/-! From unrestricted circuits to short relations.

A block is empty, a single auxiliary variable, or a pair of boundary
variables. All equations on three blocks have cost at most six. An
assignment satisfying them and vanishing on inputs must vanish everywhere
in the presentation constructed below. No freshness or depth assumption.
-/
namespace MC.Short
abbrev Test := Mask → Bool
abbrev SetList := List Mask
set_option maxHeartbeats 1200000

inductive Block (B S : SetList) (f : Test) : Mask → Bool → Prop where
  | empty : Block B S f 0 false
  | slot {v} : v ∈ S → Block B S f v (f v)
  | pair {a b} : a ∈ B → b ∈ B → Block B S f (a ^^^ b) (f a ^^ f b)

def Agrees (B S : SetList) (f : Test) : Prop :=
  ∀ ⦃x y z i j k⦄, Block B S f x i → Block B S f y j → Block B S f z k →
    x ^^^ y = z → (i ^^ j) = k

def Zero (f : Test) (A : SetList) := ∀ x ∈ A, f x = false

def Determines (B S : SetList) := ∀ f, Agrees B S f → Zero f inputs → Zero f (B ++ S)

def Available (B S : SetList) (x : Mask) :=
  x = 0 ∨ x ∈ S ∨ ∃ b ∈ B, ∃ c ∈ B, x = b ^^^ c

variable {B S T : SetList} {f : Test} {o : Test} {x y z : Mask} {i j : Bool}

theorem Block.mono (p : Block B S f x i) (sub : S ⊆ T) : Block B T f x i := by
  cases p with
  | empty => exact .empty
  | slot h => exact .slot (sub h)
  | pair h k => exact .pair h k

theorem Agrees.weaken (a : Agrees B T f) (sub : S ⊆ T) : Agrees B S f := by
  intro _ _ _ _ _ _ h k l
  exact a (h.mono sub) (k.mono sub) (l.mono sub)

theorem Block.available (p : Block B S f x i) : Available B S x := by
  cases p with
  | empty => exact .inl rfl
  | slot h => exact .inr (.inl h)
  | @pair b c h k => exact .inr (.inr ⟨b,h,c,k,rfl⟩)

theorem Available.block (p : Available B S x) (g : Test) : ∃ v, Block B S g x v := by
  rcases p with rfl | m | ⟨b,h,c,k,rfl⟩
  · exact ⟨_,.empty⟩
  · exact ⟨_,.slot m⟩
  · exact ⟨_,.pair h k⟩

theorem Available.mono (p : Available B S x) (sub : S ⊆ T) : Available B T x := by
  obtain ⟨_,h⟩ := p.block (fun _ => false)
  exact (h.mono sub).available

theorem Agrees.add (a : Agrees B S f) (p : Block B S f x i) (q : Block B S f y j)
    (r : Available B S z) (e : x ^^^ y = z) : Block B S f z (i ^^ j) := by
  obtain ⟨v,h⟩ := r.block f
  rw [a p q h e]
  exact h

theorem Agrees.unique (a : Agrees B S f) (p : Block B S f x i) (q : Block B S f x j) :
    i = j := by
  simpa using a p .empty q (by simp)

def Solved (B S : SetList) (f : Test) (x : Mask) (odd : Bool) : Prop :=
  if odd then ∃ b ∈ B, Block B S f (x ^^^ b) (f b)
  else Block B S f x false

theorem Solved.mono {o : Bool} (p : Solved B S f x o) (sub : S ⊆ T) : Solved B T f x o := by
  cases o
  · exact Block.mono p sub
  · obtain ⟨b,h,v⟩ := p
    exact ⟨b,h,v.mono sub⟩

theorem atBoundary (a : Agrees B S f) (p : Solved B S f x true) (hx : x ∈ B) :
    f x = false := by
  obtain ⟨b,h,r⟩ := p
  have e := a.unique (.pair hx h) r
  cases v : f x <;> cases w : f b <;> simp_all

/-- Choose an anchor once. The three-block equation lets every admissible
assignment use that same anchor, even when different expressions exist. -/
theorem anchor (a : Agrees B S f) (p : Solved B S f x true)
    {b : Mask} (hb : b ∈ B) (useB : Available B S (x ^^^ b)) :
    Block B S f (x ^^^ b) (f b) := by
  obtain ⟨c,hc,r⟩ := p
  have e := a.add r (.pair hc hb) useB (by rw [BitVec.xor_assoc x c]; simp [← BitVec.xor_assoc c c b])
  simpa [← Bool.xor_assoc] using e

def AnchorAt (B S : SetList) (x b : Mask) :=
  b ∈ B ∧ Available B S (x ^^^ b) ∧ (x ∈ B → b = x)

theorem chooseAnchor (p : Solved B S f x true) : ∃ b, AnchorAt B S x b := by
  by_cases hx : x ∈ B
  · exact ⟨x,hx,.inl (by simp),fun _ => rfl⟩
  obtain ⟨b,hb,r⟩ := p
  exact ⟨b,hb,r.available,fun h => (hx h).elim⟩

def GoodStep (o : Test) (B S : SetList) (x y z : Mask) (ox oy oz : Bool)
    (n : Nat) (ext : SetList) : Prop :=
  ext.length ≤ n ∧ (∀ u ∈ ext, o u = false) ∧
  ∀ f, Agrees B (ext ++ S) f →
    Solved B (ext ++ S) f x ox → Solved B (ext ++ S) f y oy →
    Solved B (ext ++ S) f z oz ∧ (Zero f B → Zero f ext)

def fee (B : SetList) (x y : Mask) := if x ∈ B ∨ y ∈ B then 0 else 1

def Additive (o : Test) := ∀ x y, o (x ^^^ y) = (o x ^^ o y)

private theorem oneOdd {b : Mask} (ob : ∀ u ∈ B, o u = true)
    (lin : Additive o) (oz : o z = true) (e : x ^^^ y = z)
    (ab : AnchorAt B S x b) (ev : Available B S y) :
    ∃ ext, GoodStep o B S x y z true false true (fee B x z) ext := by
  obtain ⟨hb,tail,atX⟩ := ab
  by_cases av : Available B S (z ^^^ b)
  · refine ⟨[], Nat.zero_le _, by simp, ?_⟩
    simp only [List.nil_append]
    intro g a hx hy
    have h := a.add (anchor a hx hb tail) (show Block B S g y false from hy) av
      (by rw [← e, BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm b y])
    rw [Bool.xor_false] at h
    exact ⟨⟨b,hb,h⟩,by simp [Zero]⟩
  · have paid : fee B x z = 1 := by
      unfold fee
      apply if_neg
      rintro (h|h)
      · apply av
        rw [atX h,show z ^^^ x = y by rw [← e, BitVec.xor_comm x y, BitVec.xor_assoc]; simp]
        exact ev
      · exact av (.inr (.inr ⟨z,h,b,hb,rfl⟩))
    refine ⟨[z ^^^ b],by simp [paid],by simp [lin _ _,oz,ob b hb],?_⟩
    intro g a hx hy
    have sub : S ⊆ [z ^^^ b] ++ S := by simp
    have r := anchor a hx hb (tail.mono sub)
    have s : Block B ([z ^^^ b] ++ S) g (z ^^^ b) (g (z ^^^ b)) := .slot (by simp)
    have t := a r (show Block B ([z ^^^ b] ++ S) g y false from hy) s (by rw [← e, BitVec.xor_assoc, BitVec.xor_assoc, BitVec.xor_comm b y])
    rw [Bool.xor_false] at t
    refine ⟨⟨b,hb,t.symm ▸ s⟩,?_⟩
    intro hz u hu
    rw [List.mem_singleton.mp hu,← t,hz _ hb]

private theorem twoOdd {b c : Mask} (ob : ∀ u ∈ B, o u = true)
    (lin : Additive o) (ox : o x = true) (oy : o y = true) (e : x ^^^ y = z)
    (ab : AnchorAt B S x b) (ac : AnchorAt B S y c) (ez : Available B S z) :
    ∃ ext, GoodStep o B S x y z true true false (fee B x y) ext := by
  obtain ⟨hb,tb,atX⟩ := ab
  obtain ⟨hc,tc,atY⟩ := ac
  let w := (x ^^^ b) ^^^ (y ^^^ c)
  have finish {T : SetList} {g : Test} (sub : S ⊆ T) (a : Agrees B T g)
      (r : Block B T g w (g b ^^ g c)) : Solved B T g z false := by
    have h := a.add r (.pair hb hc) (ez.mono sub) (by unfold w; rw [← e, BitVec.xor_assoc x b (y ^^^ c), ← BitVec.xor_assoc b y c, BitVec.xor_comm b y, BitVec.xor_assoc y b c, ← BitVec.xor_assoc x y]; simp [BitVec.xor_assoc])
    rw [Bool.xor_self] at h
    exact h
  by_cases av : Available B S w
  · refine ⟨[],Nat.zero_le _,by simp,?_⟩
    simp only [List.nil_append]
    intro g a hx hy
    have r := a.add (anchor a hx hb tb) (anchor a hy hc tc) av rfl
    exact ⟨finish (fun _ m => m) a r, by simp [Zero]⟩
  · have paid : fee B x y = 1 := by
      unfold fee
      apply if_neg
      rintro (h|h)
      · apply av
        simpa [w,atX h] using tc
      · apply av
        simpa [w,atY h] using tb
    have ow : o w = false := by simp [w,lin _ _,ox,oy,ob b hb,ob c hc]
    refine ⟨[w],by simp [paid],by simp [ow],?_⟩
    intro g a hx hy
    have sub : S ⊆ [w] ++ S := by simp
    have s : Block B ([w] ++ S) g w (g w) := .slot (by simp)
    have t := a (anchor a hx hb (tb.mono sub)) (anchor a hy hc (tc.mono sub)) s rfl
    refine ⟨finish sub a (t.symm ▸ s),?_⟩
    intro hz u hu
    rw [List.mem_singleton.mp hu,← t,hz _ hb,hz _ hc]
    rfl

/-- A gate pays once exactly when both odd entries are outside B. -/
def charge (B : SetList) (o : Test) (g : Gate) : Nat :=
  if o g.1 then
    if o g.2 then fee B g.1 g.2 else fee B g.1 (val g)
  else if o g.2 then fee B g.2 (val g) else 0

def hh (B : SetList) (o : Test) (gs : List Gate) := (gs.map (charge B o)).sum

def blank : Test := fun _ => false

private theorem step (ob : ∀ u ∈ B, o u = true) (lin : Additive o)
    (sx : Solved B S blank x (o x)) (sy : Solved B S blank y (o y))
    (ev : o (x ^^^ y) = false → Available B S (x ^^^ y)) :
    ∃ ext, GoodStep o B S x y (x ^^^ y) (o x) (o y) (o (x ^^^ y))
      (charge B o (x,y)) ext := by
  unfold charge val
  cases ox : o x <;> cases oy : o y <;>
    simp only [lin x y,ox,oy,Bool.false_xor,Bool.true_xor,Bool.not_false,Bool.not_true,
      Bool.false_eq_true, if_false,if_true] at sx sy ev ⊢
  · refine ⟨[],by simp,by simp,?_⟩
    simp only [List.nil_append]
    intro f a p q
    have h := a.add (show Block B S f x false from p) (show Block B S f y false from q)
      (ev True.intro) rfl
    exact ⟨h,by simp [Zero]⟩
  · obtain ⟨c,ac⟩ := chooseAnchor sy
    obtain ⟨ext,m,n,h⟩ := oneOdd (z := x ^^^ y) ob lin (by simp [lin x y,ox,oy])
      (BitVec.xor_comm y x) ac (show Block B S blank x false from sx).available
    exact ⟨ext,m,n,fun f a p q => h f a q p⟩
  · obtain ⟨b,ab⟩ := chooseAnchor sx
    exact oneOdd ob lin (by simp [lin x y,ox,oy]) rfl ab
      (show Block B S blank y false from sy).available
  · obtain ⟨b,ab⟩ := chooseAnchor sx
    obtain ⟨c,ac⟩ := chooseAnchor sy
    exact twoOdd ob lin ox oy rfl ab ac (ev True.intro)

private theorem assemble {gs : List Gate} {Q : SetList}
    (hw : wellFormed gs = true) (lin : Additive o) (ob : ∀ u ∈ B, o u = true)
    (ib : inputs ⊆ B) (ev : ∀ x ∈ wires gs, o x = false → Available B Q x) :
    ∃ A : SetList, A.length ≤ hh B o gs ∧ (∀ u ∈ A, o u = false) ∧
      ∀ f, Agrees B (A ++ Q) f → Zero f inputs →
        (∀ x ∈ wires gs, Solved B (A ++ Q) f x (o x)) ∧ (Zero f B → Zero f A) := by
  induction gs with
  | nil =>
    refine ⟨[],Nat.zero_le _,by simp,?_⟩
    intro f _ fi
    refine ⟨?_,by simp [Zero]⟩
    intro x hx
    have b := ib (show x ∈ inputs from hx)
    rw [ob _ b]
    refine ⟨x,b,?_⟩
    rw [BitVec.xor_self,fi x hx]
    exact .empty
  | cons g gs ih =>
    obtain ⟨⟨hx,hy⟩,wt⟩ := wf_cons.mp hw
    rw [wires_cons] at ev
    obtain ⟨A,bound,even,h⟩ := ih wt (fun x m => ev x (List.mem_cons_of_mem _ m))
    have blankOK : Agrees B (A ++ Q) blank := by
      intro x y z i j k p q r _
      cases p <;> cases q <;> cases r <;> rfl
    have init := (h blank blankOK (fun _ _ => rfl)).1
    obtain ⟨ext,m,n,add⟩ := step ob lin (init g.1 hx) (init g.2 hy)
      (fun e => (ev _ List.mem_cons_self e).mono (by simp))
    refine ⟨ext ++ A,?_,?_,?_⟩
    · rw [List.length_append]
      exact Nat.add_le_add m bound
    · intro u hu
      exact (List.mem_append.mp hu).elim (n u) (even u)
    · rw [List.append_assoc]
      intro f a fi
      have sub : A ++ Q ⊆ ext ++ (A ++ Q) := by simp
      obtain ⟨prior,oldZero⟩ := h f (a.weaken sub) fi
      obtain ⟨newVal,newZero⟩ := add f a ((prior _ hx).mono sub) ((prior _ hy).mono sub)
      constructor
      · intro u hu
        rw [wires_cons] at hu
        rcases List.mem_cons.mp hu with rfl|t
        · exact newVal
        · exact (prior _ t).mono sub
      · intro bz u hu
        exact (List.mem_append.mp hu).elim (newZero bz u) (oldZero bz u)

/-- Every missing even mask can be used directly, every represented mask
can be expanded as a pair. The additional slot budget is the HH count. -/
theorem presentation {gs : List Gate} {Q : SetList}
    (hw : wellFormed gs = true) (lin : Additive o) (ob : ∀ u ∈ B, o u = true)
    (ib : inputs ⊆ B) (bw : B ⊆ wires gs) (qw : Q ⊆ wires gs)
    (oq : ∀ x ∈ Q, o x = false)
    (ev : ∀ x ∈ wires gs, o x = false → Available B Q x) :
    ∃ S : SetList, S.length ≤ Q.length + hh B o gs ∧
      (∀ u ∈ S, o u = false) ∧ Determines B S := by
  obtain ⟨A,bound,even,h⟩ := assemble hw lin ob ib ev
  refine ⟨A ++ Q,by rw [List.length_append]; omega,?_,?_⟩
  · intro u hu
    exact (List.mem_append.mp hu).elim (even u) (oq u)
  intro f a fi
  obtain ⟨ok,zero⟩ := h f a fi
  have bz : Zero f B := by
    intro x hx
    have p := ok x (bw hx)
    rw [ob x hx] at p
    exact atBoundary a p hx
  intro x hx
  rcases List.mem_append.mp hx with m|m
  · exact bz x m
  rcases List.mem_append.mp m with m|m
  · exact zero bz x m
  have p := ok x (qw m)
  rw [oq x m] at p
  exact a.unique (.slot (List.mem_append.mpr (.inr m))) p

#print axioms MC.Short.presentation
end MC.Short
