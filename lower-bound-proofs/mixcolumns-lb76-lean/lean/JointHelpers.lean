import SideFirst
import SideSplit
import SideOpening

namespace MC.Cut.Strip.Fold.Triad.Triple
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
variable {F : List Gate} {x y : Mask} {g h : Gate} {i j : Nat}

def helper (g : Gate) := live g && !terminal g
def Pair (i j : Nat) := (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0)
def Small (F : List Gate) := (F.filter helper).length ≤ 6

theorem extraCost (F : List Gate) :
    (F.filter terminal).length + (F.filter helper).length = (F.filter live).length := by
  induction F with
  | nil => simp
  | cons g F ih =>
    have : terminal g → live g := fun u => (Bool.and_eq_true_iff.mp u).1
    have : helper g ↔ live g ∧ ¬terminal g := by simp [helper]
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

theorem collide (sz : Small F) (m : g ∈ F) (n : h ∈ F)
    (u : helper g) (v : helper h)
    (P : Gate → Bool) (w : 5 ≤ (F.filter P).length)
    (incl : ∀ e, P e → helper e) (a : ¬P g) (b : ¬P h) : g = h := by
  let Q := fun e => helper e && !P e
  have l : (F.filter P).length + (F.filter Q).length = (F.filter helper).length := by
    suffices ∀ L : List Gate, (L.filter P).length + (L.filter Q).length = (L.filter helper).length from this F
    intro L
    induction L with
    | nil => simp
    | cons e L ih =>
      have : Q e ↔ helper e ∧ ¬P e := by simp [Q]
      have := incl e
      rw [List.filter_cons,List.filter_cons,List.filter_cons]
      grind only [List.length_cons]
  have z : (F.filter Q).length ≤ 1 := by unfold Small at sz;omega
  have a1 : g ∈ F.filter Q := List.mem_filter.mpr ⟨m,by simp [Q,u,a]⟩
  have a2 : h ∈ F.filter Q := List.mem_filter.mpr ⟨n,by simp [Q,v,b]⟩
  generalize F.filter Q = L at z a1 a2
  match L with
  | [] => contradiction
  | [e] => simp at a1 a2; exact a1.trans a2.symm
  | _::_::_ => simp at z

theorem onePure (p : Valid F) (ij : Pair i j) (sz : Small F) :
    ∃ h : MC.Side.Val, ∀ x ∈ wires F, nib j x = 0 →
      face i x ∈ MC.Side.base ++ MC.Side.targets ++ [h] := by
  let K := fun g => g ∈ F ∧ helper g ∧ nib j (val g) = 0
  have s : i = 0 ∨ i = 3 := ij.imp And.left And.left
  have t : j = 0 ∨ j = 3 := ij.symm.imp And.right And.right
  have z : ∀ g, K g → ¬aux j g := by
    intro g k
    have a : face j (val g) ∈ MC.Side.base := by
      rw [face,k.2.2]
      exact (show ∀ y : Nib, y ++ (0 : Nib) ∈ MC.Side.base by native_decide) _
    simp [aux,a]
  obtain ⟨h,d⟩ : ∃ h : MC.Side.Val, ∀ g, K g → face i (val g) = h := by
    by_cases a : ∃ g, K g
    · obtain ⟨g,u⟩ := a
      refine ⟨face i (val g),?_⟩
      intro k v
      have sub : ∀ e, aux j e → helper e := by
        intro e q
        exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp q).1,by
          have r : ¬terminal e := fun c => disjoint j t c q
          simpa using r⟩
      have e := collide sz v.1 u.1 v.2.1 u.2.1 (aux j) (five p t MC.Side.lower) sub (z _ v) (z _ u)
      rw [e]
    exact ⟨0,fun g v => (a ⟨g,v⟩).elim⟩
  refine ⟨h,?_⟩
  intro x m q
  rcases liveSource p ij m with a|⟨g,b,l,y,r⟩
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl a)))
  rw [←y]
  by_cases v : terminal g
  · have k := disjoint i s v
    have t : face i (val g) ∈ MC.Side.base ++ MC.Side.targets := by
      by_cases u : face i (val g) ∈ MC.Side.base ++ MC.Side.targets
      · exact u
      exact (k (by unfold aux;rw [l];simp only [Bool.true_and];simpa using u)).elim
    exact List.mem_append.mpr (.inl t)
  have k := d _ ⟨b,by simp [helper,l,v],r.trans q⟩
  exact List.mem_append.mpr (.inr (by simp [k]))

def laneSet : List Nib := [0,5,10,15]
def units : List Nib := [1,2,4,8]

theorem mixedSplit (p : Valid F) (ij : Pair i j) (sz : Small F) :
    ∃ x ∈ wires F, ∃ y ∈ wires F, nib j x ≠ 0 ∧ nib j x = nib j y ∧
      nib i x ^^^ nib i y ∉ laneSet ++ units := by
  obtain ⟨h,d⟩ := onePure p ij sz
  apply Classical.byContradiction;intro no
  apply noSingleton h
  intro t mt
  obtain ⟨a,b,m,n,e,k,u,v⟩ := splitTarget p ij mt
  have r : nib i a ^^^ nib i b ∉ laneSet ++ units := by
    have l : ∀ y ∈ MC.Side.targets, BitVec.extractLsb' 0 4 y ∉ laneSet ++ units := by native_decide
    have q := l t mt
    rw [←e] at q
    have cut : BitVec.extractLsb' 0 4 (face i a ^^^ face i b) = nib i a ^^^ nib i b := by
      unfold face; bv_decide
    rw [cut] at q;exact q
  have z : nib j a = 0 := Classical.byContradiction fun h => no ⟨a,m,b,n,h,k,r⟩
  have y := k.symm.trans z
  exact ⟨_,d _ m z,_,d _ n y,e,fun x => u (Prod.ext x z),fun x => v (Prod.ext x y)⟩

theorem helperSource (p : Valid F) (ij : Pair i j) (m : x ∈ wires F)
    (a : nib i x ≠ 0) (b : nib j x ≠ 0) :
    ∃ g ∈ F, helper g ∧ nib i (val g) = nib i x ∧ nib j (val g) = nib j x := by
  obtain ⟨g,h,l,y,z⟩ := (rawOrLive p ij m).resolve_left
    (fun v => v.2.elim b a)
  have r : nib i (val g) = nib i x := by unfold face at y; bv_decide
  have d : nib i (val g) ≠ 0 := r ▸ a
  have e : nib j (val g) ≠ 0 := z ▸ b
  have q : ¬terminal g := by
    intro no
    have tr := Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp no).2
    have v : nib 3 (val g) = 0 ∨ nib 0 (val g) = 0 :=
      tr.imp (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1) (fun q => beq_iff_eq.mp (Bool.and_eq_true_iff.mp q).1)
    rcases ij with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact v.elim e d
    exact v.elim d e
  exact ⟨g,h,by simp [helper,l,q],r,z⟩
end MC.Cut.Strip.Fold.Triad.Triple
