import MixAxis
import MixedCatalog
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open MC.Side.Optimal
set_option maxHeartbeats 4500000
set_option maxRecDepth 16000
noncomputable section
variable {F L K : List Gate} {g : Gate} {i j : Nat} {x : Mask} {f : Nib → Nib}

theorem permTight {α : Type} [DecidableEq α] {A B : List α} (n : A.Nodup)
    (s : A ⊆ B) (e : B.length ≤ A.length) : A.Perm B := by
  induction A generalizing B with
  | nil =>
    have z : B = [] := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero e)
    rw [z]
  | cons a A ih =>
    have v := s (List.mem_cons_self ..)
    obtain ⟨nv,w⟩ := List.nodup_cons.mp n
    have u : A ⊆ B.erase a := by
      intro x m
      exact (List.mem_erase_of_ne (by intro h;subst x;contradiction)).mpr
        (s (List.mem_cons_of_mem _ m))
    have q := ih w u (by rw [List.length_erase_of_mem v];simp at e;omega)
    exact (List.Perm.cons _ q).trans (List.perm_cons_erase v).symm

def activeList (F : List Gate) (j : Nat) :=
  F.filter (fun g => Triple.live g && nib j (val g) != 0)
def transfers (F : List Gate) (j : Nat) :=
  (activeList F j).filter (fun g => nib j (parent0 j g) == 0)
def signal (i j : Nat) (g : Gate) := nib i (parent0 j g)
def label (j : Nat) (g : Gate) := nib j (val g)

theorem transOf (h : g ∈ F) (u : Triple.live g) (d : nib j (val g) ≠ 0)
    (z : nib j g.1 = 0 ∨ nib j g.2 = 0) : g ∈ transfers F j := by
  have a : nib j (parent0 j g) = 0 := by
    unfold parent0;split
    · assumption
    · exact z.resolve_left (by assumption)
  exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨h,Bool.and_eq_true_iff.mpr ⟨u,bne_iff_ne.mpr d⟩⟩,beq_iff_eq.mpr a⟩

theorem coversAll (p : Valid F) (s : Triple.Pair i j)
    (cover : (transfers F j).map (signal i j) ⊆ nibSums (L.map (signal i j)))
    (m : x ∈ wires F) (t : nib j x ≠ 0) : nib i x ∈ nibSums (L.map (signal i j)) := by
  refine sourceClosure p s ?_ m t
  intro v a
  obtain ⟨g,b,rfl⟩ := List.mem_map.mp a
  obtain ⟨u,h⟩ := List.mem_filter.mp b
  obtain ⟨help,r,d⟩ := of_decide_eq_true h
  have w : Triple.live g := (Bool.and_eq_true_iff.mp help).1
  apply cover
  exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨u,Bool.and_eq_true_iff.mpr ⟨w,bne_iff_ne.mpr r⟩⟩,beq_iff_eq.mpr d⟩,rfl⟩

theorem align {A : List Gate} (sub : L ⊆ A) (nd : L.Nodup) (n : A.Nodup) :
    ∃ K : List Gate, (L ++ K).Perm A ∧ ∀ g, g ∈ K ↔ g ∈ A ∧ g ∉ L := by
  let J := A.filter (fun x => decide (x ∈ L))
  have v : L ⊆ J := fun x t => List.mem_filter.mpr ⟨sub t,decide_eq_true t⟩
  have w : J ⊆ L := fun x t => of_decide_eq_true (List.mem_filter.mp t).2
  have eq := permTight nd v (subLen (n.filter _) w)
  exact ⟨_,(eq.append_right _).trans (List.filter_append_perm _ A),by simp⟩

def Drops (F K : List Gate) (i j : Nat) (f : Nib → Nib) :=
  ∀ g ∈ F, Triple.live g → nib j (val g) ≠ 0 → g ∉ K →
    (nib j g.1 = 0 ∧ tuned j i f g.1 = 0) ∨ (nib j g.2 = 0 ∧ tuned j i f g.2 = 0)

theorem dropFit (p : Valid F) (sub : L ⊆ transfers F j) (nd : L.Nodup)
    (ind : (nibSums (L.map (signal i j))).Nodup) :
    ∃ K f, (L ++ K).Perm (activeList F j) ∧
      (f 0 = 0 ∧ ∀ x y, f (x ^^^ y) = f x ^^^ f y) ∧ Drops F K i j f := by
  obtain ⟨K,t,w⟩ := align (A:=activeList F j)
    (fun _ v => (List.mem_filter.mp (sub v)).1) nd ((gatesND p.fr).filter _)
  obtain ⟨f,l,r⟩ := fitNib L (signal i j) (fun g => nib 7 (parent0 j g)) ind
  refine ⟨K,f,t,l,?_⟩
  intro g m d v n
  have a : g ∈ activeList F j := List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨d,bne_iff_ne.mpr v⟩⟩
  have b : g ∈ L := Classical.byContradiction (fun h => n ((w g).mpr ⟨a,h⟩))
  have u := beq_iff_eq.mp (List.mem_filter.mp (sub b)).2
  have y : tuned j i f (parent0 j g) = 0 := by
    rw [tuned,u,show f (nib i (parent0 j g)) = nib 7 (parent0 j g) from r _ b]
    bv_decide
  unfold parent0 at u y
  split at u <;> rename_i h
  · exact .inl ⟨h,by rw [if_pos h] at y;exact y⟩
  · exact .inr ⟨u,by rw [if_neg h] at y;exact y⟩

theorem targetSources (s : Triple.Pair i j)
    (l : f 0 = 0) : MC.Side.targets ⊆ outputs.map (tuned j i f) := by
  have e : MC.Side.targets ⊆ (outputs.filter (fun x => nib i x == 0)).map (face j) := by
    rcases s with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  intro t m
  obtain ⟨x,h,rfl⟩ := List.mem_map.mp (e m)
  obtain ⟨h,z⟩ := List.mem_filter.mp h
  exact List.mem_map.mpr ⟨x,h,by rw [tuned,face,beq_iff_eq.mp z,l];simp⟩

end
end MC.Cut.Strip.Fold.Triad.TwoGap
