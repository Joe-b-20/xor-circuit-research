import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Core.Trim TwoHoles

/-- Only the root classes reached by the selected requests matter. -/
def atKeys (J : List Gate) (T : List (Nib × Mask)) :=
  ∀ a ∈ T, ∃ g ∈ J, key a.2 = key g.1

theorem moveAtKeys {J : List Gate} (h : atKeys J T) (e : key x = key y) :
    atKeys J (moved x y T) := by
  have r : atKeys J (rest x T) := fun a m => h _ (List.mem_filter.mp m).1
  unfold moved
  split
  · exact r
  next n =>
    obtain ⟨a,m,eq⟩ := List.mem_map.mp (TwoHoles.hitExists n)
    obtain ⟨g,j,ag⟩ := h _ m
    intro v t
    rcases List.mem_cons.mp t with rfl|u
    · exact ⟨g,j,e.symm.trans ((congrArg key eq.symm).trans ag)⟩
    exact r _ u

/-- Stop at repeated roots, retaining all residual requests and their classes.
    The edges still need at most one extra nontrivial signature for each
    endpoint beyond the last three. -/
theorem traceThree {J : List Gate} (f : forest R I)
    (w : supported T (I.map val ++ R)) (b : balanced T) (m : mass T = 0)
    (h : known T U) (keys : atKeys J T) :
    ∃ (L S : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = I.map edge ∧
       supported S R ∧ balanced S ∧ atKeys J S ∧
       (∀ k, single k → subsum (L++S) k = subsum T k) ∧
       V.length ≤ U.length + (T.length-3) ∧ U ⊆ V ∧ known L V := by
  induction I generalizing T U with
  | nil =>
    exact ⟨[],T,U,rfl,w,b,keys,fun _ _ => rfl,Nat.le_add_right _ _,
      List.Subset.refl _,fun _ j => (List.not_mem_nil j).elim⟩
  | cons g G ih =>
    obtain ⟨e,a,c,f'⟩ := f
    have m' : mass (moved (val g) (tail g) T) = 0 := by
      unfold mass
      rw [moveRead (x:=val g) (y:=tail g) (b:=fun _ => true) rfl]
      exact m
    obtain ⟨V,u,hs,ch,l⟩ := moveStep (val g) (tail g) m h
    obtain ⟨L,D,W,d,sw,bd,dk,t,z,sub,r⟩ := ih f'
      (shrink (val g) (tail g) w (.inr c)) (moveBal b e) m' hs (moveAtKeys keys e)
    refine ⟨(hit (val g) T,edge g)::L,D,W,?_,sw,bd,dk,?_,Nat.le_trans z l,
      List.Subset.trans u sub,?_⟩
    · simp only [List.map_cons,d]
    · intro k o
      rw [List.cons_append,subsum_cons,t k o,moveSub o (val g) (tail g) T,a]
    intro i j
    rcases List.mem_cons.mp j with rfl|v
    · exact ch.imp_right (fun w => sub w)
    exact r _ v

theorem zeroAtKeys {J : List Gate} (sw : supported S (base F)) (b : balanced S)
    (keys : atKeys J S)
    (h : ∀ g ∈ J, ∀ x ∈ base F, ∀ y ∈ base F, key x = key g.1 → key y = key g.1 →
        (x ^^^ y) &&& TwoHoles.in12 = 0)
    (i : Nat) (mi : i ∈ axes8) : TwoHoles.reads (atBit S i) = 0 := by
  obtain ⟨P,hp,n,k⟩ := plainReps (S.map Prod.snd)
  have cov : represents (S.map Prod.snd) P := by
    intro x mx
    obtain ⟨y,my,eq⟩ := List.mem_map.mp (k (List.mem_map_of_mem mx))
    obtain ⟨a,j,rfl⟩ := List.mem_map.mp mx
    obtain ⟨v,w,rfl⟩ := List.mem_map.mp (hp my)
    obtain ⟨g,l,kx⟩ := keys _ j
    exact ⟨_,my,eq.symm,h g l a.2 (sw _ j) v.2 (sw _ w) kx (eq.trans kx)⟩
  obtain ⟨A,s,_,obs,r⟩ := relocate cov (T:=S) (fun _ m => List.mem_map_of_mem m)
  have bal : balanced A := fun y => (obs y).trans (b y)
  have gone : ∀ k,single k → subsum A k = subsum [] k := fun _ z => vanish n s bal z
  rw [←r i mi,sameReads gone i]
  rfl
end MC.Cut.Strip.Fold.Triad.Exterior
