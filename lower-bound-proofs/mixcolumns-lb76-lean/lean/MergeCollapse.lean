import MergeRead
import CollapseBase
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
open Core.Trim TwoHoles
variable {P : Word}

/-- A set of representatives can forget all bits outside the projection
and the input coordinates of the four requested outputs. -/
def represents (R P : Word) := ∀ x ∈ R, ∃ y ∈ P, key x = key y ∧ (x ^^^ y) &&& in12 = 0

theorem relocate (u : represents R P) (w : supported T R) :
    ∃ S, supported S P ∧ S.map Prod.fst = T.map Prod.fst ∧
      (∀ b, observe (fun x => key x == b) S = observe (fun x => key x == b) T) ∧
      (∀ i ∈ axes8, TwoHoles.reads (atBit S i) = TwoHoles.reads (atBit T i)) := by
  induction T with
  | nil => exact ⟨[],fun _ m => (List.not_mem_nil m).elim,rfl,fun _ => rfl,fun _ _ => rfl⟩
  | cons a T ih =>
    obtain ⟨s,x⟩ := a
    obtain ⟨y,m,eq,r⟩ := u x (w _ List.mem_cons_self)
    obtain ⟨S,h,j,k,d⟩ := ih (fun _ v => w _ (List.mem_cons_of_mem _ v))
    refine ⟨(s,y)::S,?_,by simp [j],?_,?_⟩
    · intro a v
      rcases List.mem_cons.mp v with rfl|b
      · exact m
      exact h _ b
    · intro b;rw [observe,observe,k,eq]
    intro i v
    have e : x.getLsbD i = y.getLsbD i := by
      have b := List.all_eq_true.mp (show axes8.all (fun j => in12.getLsbD j) by native_decide) _ v
      have f := congrArg (fun a : Mask => a.getLsbD i) r
      simp [b] at f
      exact f
    rw [readHead,readHead,d i v]
    simp [e]

theorem walkRead (p : Valid F) (inc : I ⊆ F) (f : forest R I)
    (loc : ∀ {x : Mask}, x ∈ wires F → quiet x ≠ true → x ∈ I.map val ++ R)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (cov : represents R P) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = I.map edge ∧
      early F L ∧ D.length = excess P ∧ (∀ a ∈ D, link P a.2) ∧
      (∀ i ∈ axes8, TwoHoles.reads (atBit L i) = columnSig i ^^^ TwoHoles.reads (atBit D i)) ∧
      [0,1,2,4,8] ⊆ V ∧ Reach [] V ∧ recorded L V ∧ recorded D V := by
  obtain ⟨L,T,U,u,v,w,b,a,c,d,e,r,t,l⟩ := walkForest p inc f loc out
  obtain ⟨S,h,j,k,f⟩ := relocate cov w
  have s : State S U := ⟨by rw [j];exact t.reach,t.zero,by rw [j];exact t.live⟩
  have z : balanced S := fun q => (k q).trans (b q)
  obtain ⟨D,V,sz,q,y,i,g,m⟩ := finishRoots h z s
  refine ⟨L,D,V,u,v,sz,q,?_,List.Subset.trans r i,g,List.Subset.trans l i,m⟩
  intro n mn
  rw [sameReads y n,f n mn]
  exact readEq _ _ _ (actualReads a c d e n)

theorem representativeRead (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (cov : represents (base F) P) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = labels F ∧
      early F L ∧ D.length = excess P ∧ (∀ a ∈ D, link P a.2) ∧
      (∀ i ∈ axes8, TwoHoles.reads (atBit L i) = columnSig i ^^^ TwoHoles.reads (atBit D i)) ∧
      [0,1,2,4,8] ⊆ V ∧ Reach [] V ∧ recorded L V ∧ recorded D V := by
  exact walkRead p (I:=F.filter incoming) (fun _ m => (List.mem_filter.mp m).1)
    (circuitForest p.ok.1 (List.Subset.refl (base F))) (fun h t => locate h t) out cov

/-- Only one representative is needed for any fixed shape, even when
many distinct root wires have this shape. -/
def effective (F : List Gate) := excess (collapse (base F))

theorem compressedRead (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = labels F ∧
      early F L ∧ D.length = effective F ∧ (∀ a ∈ D, link (base F) a.2) ∧
      (∀ i ∈ axes8, TwoHoles.reads (atBit L i) = columnSig i ^^^ TwoHoles.reads (atBit D i)) ∧
      [0,1,2,4,8] ⊆ V ∧ Reach [] V ∧ recorded L V ∧ recorded D V := by
  obtain ⟨L,D,V,u,v,s,q,y,i,g,l,m⟩ := representativeRead p out (P:=collapse (base F)) coverage
  refine ⟨L,D,V,u,v,s,?_,y,i,g,l,m⟩
  intro a j
  obtain ⟨x,h,b,w,e,t⟩ := q _ j
  exact ⟨x,collapse_sub _ h,b,collapse_sub _ w,e,t⟩
end MC.Cut.Strip.Fold.Triad.Exterior
