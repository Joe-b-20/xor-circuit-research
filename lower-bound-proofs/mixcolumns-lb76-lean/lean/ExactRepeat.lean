import OneRepeat
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}

/-- A single excess root fixes the ordered pair of distinct roots
up to exchanging its entries.  This statement concerns all 32 bits. -/
theorem uniqueOverPair (n : over F = 1) :
    ∃ a b : Mask, ∀ x ∈ base F, ∀ y ∈ base F, key x = key y → x ≠ y →
      (x = a ∧ y = b) ∨ (x = b ∧ y = a) := by
  obtain ⟨E,f,h,c⟩ := encodeExcess (base F)
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (h.trans n)
  refine ⟨u,f (key u),?_⟩
  intro x mx y my xy d
  have p := c x mx
  have q := c y my
  simp only [List.mem_singleton] at p q
  rcases p with rfl|p <;> rcases q with rfl|q
  · exact (d rfl).elim
  · exact .inl ⟨rfl,q.trans (congrArg f xy.symm)⟩
  · exact .inr ⟨p.trans (congrArg f xy),rfl⟩
  · exact (d (p.trans ((congrArg f xy).trans q.symm))).elim

theorem uniqueOverLink (n : over F = 1) (hx : link (base F) x) (nx : x ≠ 0)
    (hy : link (base F) y) (ny : y ≠ 0) : x = y := by
  obtain ⟨a,b,h⟩ := uniqueOverPair n
  have w {z : Mask} (l : link (base F) z) (nz : z ≠ 0) : z = a ^^^ b := by
    obtain ⟨u,mu,v,mv,k,rfl⟩ := l
    have d : u ≠ v := fun e => nz (by simp [e])
    rcases h u mu v mv k d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · rfl
    exact BitVec.xor_comm _ _
  exact (w hx nx).trans (w hy ny).symm

open TwoHoles Core.Trim
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical

theorem tightRole_nonzero {r : Nib} (h : tightRole x r U) : x ≠ 0 := by
  intro e
  have v := h.2.2.2.1
  rw [e] at v
  exact (by decide : ¬ 2 ≤ weight 0 2) v

/-- Both the displacement and its role may be fixed before choosing a link. -/
theorem exactJointUniversal (ok : Computes F)
    (low : over F + (F.filter Seventh.incoming).length + (F.filter aux2).length ≤ 16) :
    ∃ (r : Nib) (U : List Nib), r ∈ U ∧ Reach [] U ∧
      ∀ x : Mask, link (base F) x → x ≠ 0 → tightRole x r U := by
  obtain ⟨_,_,n,_,_,z,r,V,m,a,b,c⟩ := exactJoint ok low
  refine ⟨r,V,a,b,?_⟩
  intro x hx nx
  rw [uniqueOverLink n hx nx m (tightRole_nonzero c)]
  exact c
end MC.Cut.Strip.Fold.Triad.Exterior
