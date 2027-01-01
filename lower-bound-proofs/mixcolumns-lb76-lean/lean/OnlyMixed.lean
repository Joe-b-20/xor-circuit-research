import LowMixed
import QuietDouble

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}

def kept (x : Mask) := Triple.quiet x && !noise x

private theorem mixedOf (p : Valid F) (w : x ∈ wires F) (q : Triple.quiet x)
    (n : noise x) (h : code x ≠ 0) :
    ∃ g ∈ F.filter (mixed F), val g = x := by
  apply LowFacts.mixedWire p w q
  · rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide]
    unfold code nib at h
    unfold stripe
    bv_decide
  rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide]
  exact bne_iff_ne.mp n

private theorem eqKept (a : kept x) (b : kept y) (e : code x = code y) : x = y := by
  simp only [kept,noise,Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
    bne_eq_false_iff_eq,beq_iff_eq,code,nib,stripe,Mask,Code] at a b e
  bv_decide

def Narrow (F : List Gate) :=
  (noisyCodes F).length = 1 ∧
    ∀ g ∈ F, (Triple.quiet g.1 ≠ true ∨ Triple.quiet g.2 ≠ true) → sig (code (val g)) = 0

/-- With just one mixed wire, a nonzero signature on that wire must
    already have been constructed on the high stripes alone. -/
private theorem source (p : Valid F) (a : Narrow F) (w : x ∈ wires F)
    (q : Triple.quiet x) (n : noise x) (h : sig (code x) ≠ 0) :
    ∃ y, kept y ∧ code y = code x ∧ stamp F y < stamp F x := by
  have z : code x ≠ 0 := by intro c; rw [c] at h; exact h rfl
  obtain ⟨g,m,rfl⟩ := mixedOf p w q n z
  have j := (List.mem_filter.mp m).1
  have f : (F.filter (mixed F)).length = 1 := by simpa [noisyCodes] using a.1
  obtain ⟨k,b⟩ := List.length_eq_one_iff.mp f
  have no (y : Mask) (u : y ∈ wires F) (d : Triple.quiet y) (r : stamp F y < stamp F (val g))
      (e : noise y) : code y = 0 := by
    apply Classical.byContradiction;intro v
    obtain ⟨i,t,rfl⟩ := mixedOf p u d e v
    have same : i = g := by rw [b] at t m;exact (List.mem_singleton.mp t).trans (List.mem_singleton.mp m).symm
    rw [same] at r;omega
  have pair : Triple.quiet g.1 ∧ Triple.quiet g.2 := by
    have u := not_or.mp (fun c => h (a.2 _ j c))
    exact ⟨Classical.byContradiction u.1,Classical.byContradiction u.2⟩
  obtain ⟨l,r⟩ := Flow.parents p j
  obtain ⟨u,v⟩ := stampEarly p.ok.1 p.fr j
  have d := no _ l pair.1 u
  have e := no _ r pair.2 v
  have c : code (val g) = code g.1 ^^^ code g.2 := codeXor _ _
  have eitherN : noise g.1 ∨ noise g.2 := by
    simp only [noise,bne_iff_ne,val] at n ⊢;bv_decide
  rcases eitherN with t|t
  · have k := d t
    have f : noise g.2 = false := by cases y : noise g.2; rfl; have := e y;bv_decide
    exact ⟨_,by simp [kept,pair.2,f],by bv_decide,v⟩
  have k := e t
  have f : noise g.1 = false := by cases y : noise g.1; rfl; have := d y;bv_decide
  exact ⟨_,by simp [kept,pair.1,f],by bv_decide,u⟩

/-- A fresh high-only result with nonzero signature cannot have a mixed
    parent. Otherwise the mixed wire would be paired with a low-only
    value, recreating a high-only result that had already appeared. -/
theorem narrowParents (p : Valid F) (a : Narrow F) (m : g ∈ F) (q : kept (val g))
    (h : sig (code (val g)) ≠ 0) : kept g.1 ∧ kept g.2 := by
  have u := not_or.mp (fun c => h (a.2 _ m c))
  have ql := Classical.byContradiction u.1
  have qr := Classical.byContradiction u.2
  obtain ⟨l,r⟩ := Flow.parents p m
  obtain ⟨e,f⟩ := stampEarly p.ok.1 p.fr m
  have t : noise g.1 = noise g.2 := by
    have := (Bool.and_eq_true_iff.mp q).2
    simp only [noise,val,Bool.not_eq_true',bne_eq_false_iff_eq] at this ⊢
    bv_decide
  by_cases n : noise g.1 = false
  · simp [kept,ql,qr,←t,n]
  have a1 : noise g.1 := by simp_all
  have a2 : noise g.2 := t ▸ a1
  have ne (x : Mask) (w : x ∈ wires F) (y : Triple.quiet x) (v : noise x)
      (b : stamp F x < stamp F (val g)) (c : code x = code (val g)) : False := by
    obtain ⟨z,k,d,i⟩ := source p a w y v (by rwa [c])
    have := eqKept k q (d.trans c)
    rw [this] at i;omega
  have d : code (val g) = code g.1 ^^^ code g.2 := codeXor _ _
  obtain ⟨x,b,j⟩ := mixedOf p l ql a1 (fun v => ne _ r qr a2 f (by bv_decide))
  obtain ⟨y,c,k⟩ := mixedOf p r qr a2 (fun v => ne _ l ql a1 e (by bv_decide))
  have len : (F.filter (mixed F)).length = 1 := by simpa [noisyCodes] using a.1
  obtain ⟨_,i⟩ := List.length_eq_one_iff.mp len
  rw [i] at b c
  have same := (List.mem_singleton.mp b).trans (List.mem_singleton.mp c).symm
  have w : g.1 = g.2 := j.symm.trans ((congrArg val same).trans k)
  apply False.elim
  apply h
  rw [d,w,BitVec.xor_self];rfl

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
