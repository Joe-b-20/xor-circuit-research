import Count

/-!
A represented relation h = a+b+c can be imposed on an auxiliary
assignment even while we perturb an edge of an unrepresented label.
Two different missing labels cannot thereby force the same boundary
word. This proof works with arbitrary boundary and helper lists.
-/
namespace MC.Sharing
set_option maxHeartbeats 1200000

def Quiet (gs : List Gate) (B H : Word) (f : Mask → Bool) : Prop :=
  ∀ u ∈ H, ∀ t, Realized gs B u t → parity f t = f u

def Meets (gs : List Gate) (u i m : Mask) : Prop :=
  ∃ g ∈ gs, (eqn g).Perm [u,i,m]

def Missing (gs : List Gate) (B H : Word) (m : Mask) : Prop :=
  m ∉ B ∧ m ∉ H ∧ ¬ Represents gs B m

def mark (m h : Mask) (w : Word) := w.contains m && w.contains h

private theorem exchange {a b : Word} (p : a.Perm b) (m h : Mask) :
    mark m h a = mark m h b := by
  apply Bool.eq_iff_iff.mpr
  simp only [mark,Bool.and_eq_true,List.contains_iff_mem,p.mem_iff]

private theorem cancel (h a b c e : Bool)
    (p : h = (a ^^ e)) (q : b = (c ^^ e)) :
    (a ^^ (b ^^ c)) = h := by
  rw [p,q]
  cases a <;> cases c <;> cases e <;> rfl

theorem quiet_mark {gs : List Gate} {B H : Word} {m h : Mask} {f : Mask → Bool}
    (miss : Missing gs B H m)
    (hf : ∀ g ∈ gs, parity f (eqn g) = mark m h (eqn g)) :
    Quiet gs B H f := by
  obtain ⟨mb,mh,mr⟩ := miss
  intro u hu t ht
  obtain ⟨a,ha,b,hb,c,hc,pt,g,hg,k,hk,pg,pk⟩ := ht
  have ne : m ≠ b ^^^ c := by
    intro eq
    subst m
    exact mr ⟨b,hb,c,hc,rfl,k,hk,pk⟩
  have nu : m ≠ u := fun eq => mh (eq.symm ▸ hu)
  have na : m ≠ a := fun eq => mb (eq.symm ▸ ha)
  have nb : m ≠ b := fun eq => mb (eq.symm ▸ hb)
  have nc : m ≠ c := fun eq => mb (eq.symm ▸ hc)
  have p := hf g hg
  have q := hf k hk
  rw [parity_perm pg,exchange pg] at p
  rw [parity_perm pk,exchange pk] at q
  rw [parity_perm pt]
  simp [mark,parity,nu,na,nb,nc,ne] at p q ⊢
  exact cancel _ _ _ _ (f (b ^^^ c)) p q

/-- A certificate describes two contacts of a missing label and a
formal relation modulo the represented equations. In a binary vector
calculation the final condition follows by writing W plus the four
signals as an XOR of realized relations. -/
def Marker (gs : List Gate) (B H : Word) (m : Mask) (W : Word) : Prop :=
  Missing gs B H m ∧
    ∃ u ∈ H, ∃ v ∈ H, ∃ a ∈ B, ∃ b ∈ B, u ≠ v ∧
      Meets gs u a m ∧ Meets gs v b m ∧
      ∀ f, Quiet gs B H f → parity f W = (f u ^^ (f a ^^ (f v ^^ f b)))

private theorem mark_value {gs : List Gate} {B H : Word} {m n h : Mask}
    {f : Mask → Bool} {W : Word}
    (M : Missing gs B H m) (N : Missing gs B H n)
    (Dis : ∀ x ∈ H, x ∉ B) (hh : h ∈ H)
    (hf : ∀ g ∈ gs, parity f (eqn g) = mark m h (eqn g))
    {u v a b : Mask} (hu : u ∈ H) (hv : v ∈ H) (ha : a ∈ B) (hb : b ∈ B)
    (p : Meets gs u a n) (q : Meets gs v b n)
    (eq : ∀ f, Quiet gs B H f → parity f W = (f u ^^ (f a ^^ (f v ^^ f b)))) :
    parity f W = ((decide (m = n) && decide (h = u)) ^^
                  (decide (m = n) && decide (h = v))) := by
  obtain ⟨g,hg,pg⟩ := p
  obtain ⟨k,hk,pk⟩ := q
  have x := hf g hg
  have y := hf k hk
  rw [parity_perm pg,exchange pg] at x
  rw [parity_perm pk,exchange pk] at y
  have mu : m ≠ u := fun e => M.2.1 (e.symm ▸ hu)
  have mv : m ≠ v := fun e => M.2.1 (e.symm ▸ hv)
  have ma : m ≠ a := fun e => M.1 (e.symm ▸ ha)
  have mb : m ≠ b := fun e => M.1 (e.symm ▸ hb)
  have hn : h ≠ n := fun e => N.2.1 (e ▸ hh)
  have ha' : h ≠ a := fun e => Dis _ hh (e.symm ▸ ha)
  have hb' : h ≠ b := fun e => Dis _ hh (e.symm ▸ hb)
  simp [parity,mark,mu,mv,ma,mb,hn,ha',hb'] at x y
  rw [eq _ (quiet_mark M hf)]
  rw [← x,← y]
  simp only [← Bool.xor_assoc]
  cases f u <;> cases f a <;> cases f n <;> cases f v <;> cases f b <;> rfl

theorem exclusive_marker {gs : List Gate} {B H : Word} {m n : Mask} {W : Word}
    (hw : wellFormed gs = true) (fr : Fresh gs)
    (dis : ∀ x ∈ H, x ∉ B) (p : Marker gs B H m W) (q : Marker gs B H n W) :
    m = n := by
  obtain ⟨M,u,hu,v,hv,a,ha,b,hb,uv,pa,pb,eq⟩ := p
  obtain ⟨N,s,hs,t,ht,c,hc,d,hd,_,pc,pd,eq'⟩ := q
  obtain ⟨f,hf⟩ := perturb hw fr (mark m u)
  have x := mark_value M M dis hu hf hu hv ha hb pa pb eq
  have y := mark_value M N dis hu hf hs ht hc hd pc pd eq'
  by_cases mn : m = n
  · exact mn
  · simp [mn] at y
    simp [uv,y] at x

#print axioms MC.Sharing.exclusive_marker
end MC.Sharing
