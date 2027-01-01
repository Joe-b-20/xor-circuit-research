import RippleSlide
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}
variable {g h : Spot} {f b : Flag}

def Forks (F : List Gate) (r : Nat) (g : Spot) :=
  ∃ u v, Follows F r g u ∧ Follows F r g v ∧ u ≠ v

def Firm (F : List Gate) (r : Nat) (g h : Spot) :=
  Forks F r g ∨ Follows F r g h

variable {a₀ d₀ : Spot}
theorem Wave.shrink (p : Wave F r g f) (a : ¬Firm F r g h) :
    ∃ k β, k ≠ h ∧ Wave F r k β ∧ mass F β < mass F f := by
  obtain ⟨k,b⟩ := p.consumer
  have d : k ≠ h := fun t => a (.inr (t ▸ b))
  have l (u) (v : Follows F r g u) : u = k := Classical.byContradiction
    fun e => a (.inl ⟨u,k,v,b,e⟩)
  exact ⟨k,_,d,p.advance b l,p.shrinks⟩

theorem settle (p : Wave F r g f) (q : Wave F r h b) (n : g ≠ h) :
    ∃ u v α β, Wave F r u α ∧ Wave F r v β ∧ u ≠ v ∧
      Firm F r u v ∧ Firm F r v u := by
  suffices ∀ d : Nat, ∀ {g h f b}, Wave F r g f → Wave F r h b → g ≠ h →
      mass F f + mass F b = d →
      ∃ u v α β, Wave F r u α ∧ Wave F r v β ∧ u ≠ v ∧
        Firm F r u v ∧ Firm F r v u from this _ p q n rfl
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
    intro g h f b p q n e
    by_cases a : Firm F r g h
    · by_cases z : Firm F r h g
      · exact ⟨_,_,_,_,p,q,n,a,z⟩
      obtain ⟨k,u,l,w,t⟩ := q.shrink z
      exact ih _ (show mass F f + mass F u < d by omega) p w (Ne.symm l) rfl
    obtain ⟨k,u,l,w,t⟩ := p.shrink a
    exact ih _ (show mass F u + mass F b < d by omega) w q l rfl


theorem commonConsumer (p : Valid F) (m : Site F r a) (l : Site F r d) (n : a ≠ d)
    (u : Follows F r a c₁) (v : Follows F r d c₁)
    (x : Follows F r a c₂) (y : Follows F r d c₂) : c₁ = c₂ := by
  have diff : val a.2 ≠ val d.2 := by
    intro e
    have eq : a.1 = d.1 := u.2.2.symm.trans
      ((congrArg (fun t => place F t c₁.1) e).trans v.2.2)
    exact n (Prod.ext eq (sameGate p.fr l.1 m.1 e))
  have data (k : Spot) (b : Follows F r a k) (c : Follows F r d k) :
      val k.2 = val a.2 ^^^ val d.2 := by
    unfold val;rcases b.2.1 with q|q <;> rcases c.2.1 with z|z <;>
      unfold val at * <;> bv_decide
  have eq := sameGate p.fr x.1.1 u.1.1 ((data _ u v).trans (data _ x y).symm)
  apply Prod.ext _ eq
  have no (i j : Spot) (b : Follows F r a i) (c : Follows F r d i)
      (b' : Follows F r a j) (c' : Follows F r d j) (lt : i.1 < j.1) : False := by
    have down (k : Spot) (f : Follows F r k i) (w : Follows F r k j) :
        dropHigh j.1 ∧ val k.2 ∈ box (stage F) j.1 F := by
      apply Classical.byContradiction;intro e
      have l := w.2.2;rw [place,if_neg e] at l
      have t := placeLe F (val k.2) i.1;rw [f.2.2] at t;omega
    obtain ⟨s,t⟩ := down _ b b'
    have z := (down _ c c').2
    have e := boxOut s t (nonstage m.2.1)
    have q := boxOut s z (nonstage l.2.1)
    have o : j.1=1 ∨ j.1=4 := by simpa [dropHigh] using s
    have r0 : val j.2 &&& paidMask j.1 = 0 := by
      rw [(freeAt o).2.1,data _ b' c'];bv_decide
    have u1 : j.2.1 ∈ box (stage F) j.1 F ∧ j.2.2 ∈ box (stage F) j.1 F := by
      rcases b'.2.1 with e1|e1 <;> rcases c'.2.1 with e2|e2
      · exact (diff (e1.trans e2.symm)).elim
      · exact ⟨e1 ▸ t,e2 ▸ z⟩
      · exact ⟨e2 ▸ z,e1 ▸ t⟩
      exact (diff (e1.trans e2.symm)).elim
    have h := acceptAll b'.1.1 u1.1 u1.2 s r0 p.ok.1 p.fr
    have y := (List.mem_filter.mp b'.1.2.1).2
    simp [privateAt,h] at y
  exact Nat.le_antisymm (Nat.le_of_not_gt (no _ _ x y u v)) (Nat.le_of_not_gt (no _ _ u v x y))

def Triple (F : List Gate) (r : Nat) (g h : Spot) :=
  ∃ u v w, [u,v,w].Nodup ∧ ∀ k ∈ [u,v,w], Follows F r g k ∨ Follows F r h k

theorem branchTriple (p : Valid F) (m : Site F r g) (l : Site F r h) (n : g ≠ h)
    (a : Forks F r g) (b : Forks F r h) : Triple F r g h := by
  obtain ⟨u,v,x,y,d⟩ := a
  obtain ⟨s,t,z,k,e⟩ := b
  have extra (w) (w1 : Follows F r h w) (w2 : w ≠ u ∧ w ≠ v) : Triple F r g h :=
    ⟨w,u,v,by simp [w2.1,w2.2,d],by simp [w1,x,y]⟩
  by_cases c : s = u ∨ s = v
  · by_cases f : t = u ∨ t = v
    · have o (j) (a : j = u ∨ j = v) : Follows F r g j := by rcases a with rfl|rfl <;> assumption
      exact (e (commonConsumer p m l n (o _ c) z (o _ f) k)).elim
    exact extra _ k (not_or.mp f)
  exact extra _ z (not_or.mp c)

theorem enough (p : Wave F r g f) (q : Wave F r h b) (n : g ≠ h)
    (a : Firm F r g h) (d : Firm F r h g) : Triple F r g h := by
  have z {g h} (m : Site F r g) (c : Forks F r g) (_w : Follows F r h g) :
      ∃ u v, [g,u,v].Nodup ∧ Follows F r g u ∧ Follows F r g v := by
    obtain ⟨u,v,x,y,k⟩ := c
    have no (l) (a : Follows F r g l) : g ≠ l :=
      fun h => irreflexive p.ok m.1 (h.symm ▸ a.2.1)
    exact ⟨u,v,by simp [no _ x,no _ y,k],x,y⟩
  rcases a with a|a <;> rcases d with d|d
  · exact branchTriple p.ok p.site q.site n a d
  · obtain ⟨u,v,m,x,y⟩ := z p.site a d
    exact ⟨g,u,v,m,by simp [d,x,y]⟩
  · obtain ⟨u,v,m,x,y⟩ := z q.site d a
    exact ⟨h,u,v,m,by simp [a,x,y]⟩
  exact (noCycle p.ok p.site.1 q.site.1 a.2.1 d.2.1).elim

end
end MC.Cut.Strip.Ripple
