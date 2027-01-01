import RipplePast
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

def mute (F : List Gate) (φ : Flag) (a : Spot) (i : Nat) (x : Mask) :=
  if point F i x = unit a then false else φ i x

theorem twice (F : List Gate) (x i) : place F x (place F x i) = place F x i := by
  by_cases l : dropHigh i ∧ x ∈ box (stage F) i F
  · have b := (prevPlain l.1).1;simp [place,l,b]
  simp only [place,if_neg l]

theorem Wave.advance (p : Wave F r a φ) (v : Follows F r a d)
    (b : ∀ k, Follows F r a k → k = d) : Wave F r d (mute F φ a) := by
  have zero (i x) (l : φ i x = false) : mute F φ a i x = false := by simp [mute,l]
  have base (i x) (m : x ∈ stage F) := zero i x (p.zero _ _ m)
  have mv (i x) : mute F φ a (place F x i) x = mute F φ a i x := by
    simp only [mute,point,twice,p.move]
  have rule (k) (w : Site F r k) (n : k ≠ d) :
      mute F φ a k.1 (val k.2) = (mute F φ a k.1 k.2.1 ^^ mute F φ a k.1 k.2.2) := by
    by_cases h : k = a
    · subst k
      rw [zero _ _ p.parentZero.1,zero _ _ p.parentZero.2,mute,if_pos (pointEq p.site.2.1)];rfl
    have no : ¬Follows F r a k := fun u => n (b _ u)
    obtain ⟨l,t⟩ := not_or.mp (mt (link w).mpr no)
    have q : point F k.1 (val k.2) ≠ unit a :=
      fun y => h (unitInj p.ok w.1 p.site.1 ((pointEq w.2.1).symm.trans y))
    simp only [mute,if_neg q,if_neg l,if_neg t,p.step _ w h]
  refine ⟨p.ok,v.1,base,fun _ s e _ m => zero _ _ (p.out _ s e _ m),mv,rule,?_⟩
  obtain ⟨I,z,l,t,y⟩ := Flow.before p.ok v.1.1
  have s := (List.mem_filter.mp v.1.2.1).1
  obtain ⟨u,w⟩ := p.ok.closed _ v.1.1 _ s (used v.1.2.1)
  obtain ⟨m,n⟩ := Flow.parents p.ok v.1.1
  have l1 := prior p.ok _ base mv rule z (.inl y) m l ⟨s,v.1.2.2,u⟩
  have l2 := prior p.ok _ base mv rule z (.inl y) n t ⟨s,v.1.2.2,w⟩
  have ne : d ≠ a := by intro e;subst d;exact irreflexive p.ok p.site.1 v.2.1
  have d1 : point F d.1 (val d.2) ≠ unit a :=
    fun k => ne (unitInj p.ok v.1.1 p.site.1 ((pointEq v.1.2.1).symm.trans k))
  have d2 : d.2.1 ≠ d.2.2 := by
    have b := Flow.nonzero p.ok v.1.2.1;unfold val at b;bv_decide
  have on (x) (e : point F d.1 x = unit a) : φ d.1 x = true := by
    rw [←p.move]
    exact (congrArg (fun z : Nat × Mask => φ z.1 z.2) e).trans p.start
  rw [mute,if_neg d1,p.step _ v.1 ne]
  have g : point F d.1 d.2.1 ≠ point F d.1 d.2.2 :=
    fun e => d2 (congrArg (fun t : Nat × Mask => t.2) e)
  rcases (link v.1).mp v with k|k
  · rw [mute,if_neg (fun y => g (k.trans y.symm))] at l2
    rw [on _ k,l2];rfl
  rw [mute,if_neg (fun y => g (y.trans k.symm))] at l1
  rw [on _ k,l1];rfl

def mass (F : List Gate) (φ : Flag) :=
  ((Lens.slots F).filter fun a => φ a.1 (val a.2)).length

theorem Wave.shrinks (p : Wave F r a φ) : mass F (mute F φ a) < mass F φ := by
  let keep := fun x : Spot => mute F φ a x.1 (val x.2)
  have n : (a :: (Lens.slots F).filter keep).Nodup :=
    List.nodup_cons.mpr ⟨by simp [keep,mute,pointEq p.site.2.1],(slotsDistinct p.ok).filter _⟩
  exact subLen n (ys:=(Lens.slots F).filter fun x => φ x.1 (val x.2))
    (List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨slot p.site.1 p.site.2.1,p.start⟩,by
      intro x v
      obtain ⟨u,k⟩ := List.mem_filter.mp v
      unfold keep mute at k;split at k
      · contradiction
      exact List.mem_filter.mpr ⟨u,k⟩⟩)

end
end MC.Cut.Strip.Ripple
