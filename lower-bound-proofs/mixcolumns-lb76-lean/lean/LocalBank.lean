import UniqueImpossible
import DecodeCost
import JointDebt
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open Trim
variable {M T : Mask} {a b c : Gate} {f : Mask → Mask}

def LocalClosed (F : List Gate) (B : Nat → Bool) (M : Mask) :=
  ∀ g ∈ F, across F whole B g → val g &&& M = val g →
     g.1 &&& M = g.1 ∧ g.2 &&& M = g.2

def sideLocal (F : List Gate) (B : Nat → Bool) (M : Mask) (r : Nat) (x : Mask) :=
  x ∉ stage F ∧ reaches F (singleBlock r) x ∧ reaches F (complement B) x ∧ x &&& M = x

def localPart (F : List Gate) (B : Nat → Bool) (M : Mask) (i : Nat) :=
  F.filter (fun g => decide (sideLocal F B M i (val g)))

def pool (F : List Gate) (B : Nat → Bool) (M : Mask) (i : Nat) :=
  (localPart F B M i).map val ++ (0 :: stage F)

def updated (F : List Gate) (B : Nat → Bool) (M : Mask) (f : Mask → Mask) (i : Nat) :=
  slices F B f i ++ localPart F B M i

theorem selected (h : B r) (d : reaches F (singleBlock r) x) : reaches F B x := by
  obtain ⟨i,m,q,t⟩ := d
  exact ⟨i,m,by rw [show block i = r from beq_iff_eq.mp q];exact h,t⟩

theorem localPartRun (p : Valid F) (b : B r) (c : LocalClosed F B M) :
    containsAll (0 :: stage F) (localPart F B M r) := by
  apply (subRun (F:=F) (0::stage F) (sideLocal F B M r)
    (fun _ v => List.mem_cons_of_mem _ ((stageInfo p.fr).1 v)) _
    (List.Subset.refl F) p.ok.1).1
  rintro g m ⟨n,u,v,e⟩
  have s := c g m (acrossIff.mpr ⟨n,selected b u,v⟩) e
  have f (x : Mask) (j : reaches F (singleBlock r) x) (k : reaches F (complement B) x)
      (l : x &&& M = x) : sideLocal F B M r x ∨ x ∈ 0 :: stage F := by
    by_cases q : x ∈ stage F
    · exact .inr (List.mem_cons_of_mem _ q)
    exact .inl ⟨q,j,k,l⟩
  exact ⟨f _ (follow m u).1 (follow m v).1 s.1,f _ (follow m u).2 (follow m v).2 s.2⟩

theorem localPartSub (F : List Gate) (B : Nat → Bool) (M : Mask) (r : Nat) :
    localPart F B M r ⊆ outside F B := by
  intro g t
  obtain ⟨m,k⟩ := List.mem_filter.mp t
  exact List.mem_filter.mpr ⟨m,decide_eq_true (.inr (of_decide_eq_true k).2.2.1)⟩

theorem available (p : Valid F) (a : x ∈ free F B) (r1 : reaches F (singleBlock r) x)
    (eq : x &&& M = x) : x ∈ pool F B M r := by
  apply List.mem_append.mpr
  by_cases n : x ∈ 0::stage F
  · exact .inr n
  have z : x ∉ stage F := fun m => n (List.mem_cons_of_mem _ m)
  rcases List.mem_append.mp a with t|t
  · obtain ⟨g,u,rfl⟩ := List.mem_map.mp t
    obtain ⟨m,q⟩ := List.mem_filter.mp u
    exact .inl (List.mem_map_of_mem (List.mem_filter.mpr
      ⟨m,decide_eq_true ⟨z,r1,(of_decide_eq_true q).resolve_left z,eq⟩⟩))
  rcases List.mem_cons.mp t with rfl|v
  · exact (n List.mem_cons_self).elim
  exact (z ((stageInfo p.fr).1 v)).elim

theorem poolFree (p : Valid F) (m : x ∈ pool F B M r) : x ∈ free F B :=
    (List.mem_append.mp m).elim
      (fun s => List.mem_append.mpr (.inl (List.map_subset val (localPartSub _ _ _ _) s)))
      (fun s => (outsideOK p B).2.1 s)

theorem updatedLength (F : List Gate) (B : Nat → Bool) (M : Mask) (f : Mask → Mask)
    (r : Nat) :
    (updated F B M f r).length =
      ((cone F r).filter (fun g => exclusive F B g || (val g &&& M == val g))).length := by
  have e : localPart F B M r =
      (cone F r).filter (fun g => !exclusive F B g && (val g &&& M == val g)) := by
    rw [localPart,cone,List.filter_filter]
    apply List.filter_congr
    intro g _
    apply Bool.eq_iff_iff.mpr
    simp only [sideLocal,exclusive,wanted,sees,decide_eq_true_eq,Bool.and_eq_true,
      beq_iff_eq,Bool.not_not,show (fun i => i == r) = singleBlock r from rfl]
    grind
  rw [updated,List.length_append,slices,List.length_map,e]
  generalize cone F r = L
  induction L with
  | nil => rfl
  | cons g L ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    cases u : exclusive F B g <;> cases t : (val g &&& M == val g) <;> simp <;> omega

theorem updatedBill (f : Mask → Mask) (s : 0 < (carriers F B M).length) :
    bill B (updated F B M f) < bill B (cone F) := by
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos s
  obtain ⟨q,u,_,v⟩ := mx m
  obtain ⟨n,⟨i,h,t,k⟩,w⟩ := acrossIff.mp u
  have r : block i ∈ blocks.filter B := List.mem_filter.mpr ⟨blockMem h,t⟩
  have y : g ∈ cone F (block i) := List.mem_filter.mpr ⟨q,decide_eq_true ⟨n,i,h,by simp,k⟩⟩
  have d : ¬exclusive F B g := by
    have e : wanted F (complement B) g := decide_eq_true (.inr w)
    simp [exclusive,e]
  have z : (updated F B M f (block i)).length < (cone F (block i)).length := by
    rw [updatedLength]
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨g,y,fun e => ?_⟩
    have u := beq_iff_eq.mp ((Bool.or_eq_true_iff.mp e).resolve_left d)
    exact v (by unfold ext;bv_decide)
  have low (j) : (updated F B M f j).length ≤ (cone F j).length := by
    rw [updatedLength];exact List.length_filter_le _ _
  suffices ∀ l : List Nat,
      (l.map fun j => (updated F B M f j).length).sum + (if block i ∈ l then 1 else 0) ≤
        (l.map fun j => (cone F j).length).sum by
    have a := this (blocks.filter B)
    rw [if_pos r] at a
    exact a
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    have := low j
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    by_cases e : block i = j
    · subst j;rw [if_pos List.mem_cons_self];omega
    simp only [List.mem_cons,e,false_or];omega
end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
