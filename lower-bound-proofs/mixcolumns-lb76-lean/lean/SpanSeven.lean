import MergeAll

namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Routes
open Triple
open MC.Innovations (sums)
open Seventh (incoming)
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
variable {F : List Gate} {x y : Mask} {T : List (Nib × Mask)}

def out46A (x : Mask) := x &&& (stripe 4 ||| stripe 6)
theorem out46Add (x y : Mask) :
    out46A (x ^^^ y) = out46A x ^^^ out46A y := by unfold out46A;bv_decide

/-- Visible wires get all their 4/6 information through the incoming labels. -/
theorem support46 (wf : wellFormed F) (m : x ∈ wires F) (n : ¬Triple.quiet x) :
    out46A x ∈ sums ((Exterior.labels F).map out46A) := by
  revert n
  apply ancestors (P := fun y =>
    quiet y ≠ true → out46A y ∈ sums ((Exterior.labels F).map out46A)) wf _ _ m
  · intro y my _ nq
    have init : inputs.all (fun x => quiet x || out46A x == 0) := by native_decide
    have h := (Bool.or_eq_true_iff.mp (List.all_eq_true.mp init _ my)).resolve_left nq
    rw [beq_iff_eq.mp h]
    exact Innovations.zero _
  · intro g mg a b nq
    have one : quiet g.1 = true → quiet g.2 ≠ true := by
      intro u v
      apply nq
      simp only [quiet,act,high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at u v ⊢
      unfold val;bv_decide
    rw [val,out46Add]
    by_cases l : quiet g.1 = true
    · have w : g.1 ∈ Exterior.labels F :=
        List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,by simp [Seventh.incoming,nq,l]⟩,by simp [Exterior.edge,l]⟩
      exact Innovations.add (sumsContains (List.mem_map_of_mem w)) (b (one l))
    by_cases r : quiet g.2 = true
    · have w : g.2 ∈ Exterior.labels F :=
        List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨mg,by simp [Seventh.incoming,nq,r]⟩,by simp [Exterior.edge,l]⟩
      exact Innovations.add (a l) (sumsContains (List.mem_map_of_mem w))
    exact Innovations.add (a l) (b r)

def skipped (F : List Gate) :=
  (F.filter fun g => Seventh.incoming g && !Exterior.allExt g).map Exterior.edge

theorem skippedLength (F : List Gate) : (skipped F).length + (F.filter Exterior.allExt).length =
    (F.filter Seventh.incoming).length := by
  unfold skipped
  rw [List.length_map]
  induction F with
  | nil => rfl
  | cons g L ih =>
    have h : Exterior.allExt g → Seventh.incoming g := fun k => (Bool.and_eq_true_iff.mp k).1
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

private def cold (a : Nib × Mask) := !touching1or2 a

private theorem outside46 (w : ∀ a ∈ T,
    a.2 ∈ inputs ∨ a.2 &&& in12 = 0) :
    sums (((T.map Prod.snd) ++ skipped F).map out46A) ⊆ sums ((((T.filter cold).map Prod.snd) ++ skipped F).map out46A) := by
  apply Innovations.included
  intro y m
  obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
  have keep : x ∈ (T.filter cold).map Prod.snd ++ skipped F →
      out46A x ∈ sums ((((T.filter cold).map Prod.snd) ++ skipped F).map out46A) :=
    fun m => sumsContains (List.mem_map_of_mem m)
  by_cases v : x ∈ skipped F
  · exact keep (List.mem_append.mpr (.inr v))
  obtain ⟨a,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp j).resolve_right v)
  by_cases c : cold a = true
  · exact keep (List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨k,c⟩))))
  have t : a.2 &&& in12 ≠ 0 := by simpa [cold,touching1or2] using c
  have tab : inputs.all (fun v => (v &&& in12 == 0) || out46A v == 0) :=
    by native_decide
  have j := List.all_eq_true.mp tab a.2
      ((w a k).resolve_right t)
  rw [beq_iff_eq.mp ((Bool.or_eq_true_iff.mp j).resolve_left (fun u => t (beq_iff_eq.mp u)))]
  exact Innovations.zero _

private def selected46 := primary (col 4) ++ (primary (col 7)).take 3

private theorem selectedSpec : selected46.length = 7 ∧ selected46 ⊆ outputs ∧
    selected46.all (fun x => !quiet x) = true ∧
    (sums (selected46.map out46A)).Nodup := by native_decide

/-- Four independent stripe-4 projections and three independent stripe-6
    projections are supplied by skipped labels and tokens disjoint from stripes 1 and 2. -/
theorem sevenCold (p : Valid F) {T : List (Nib × Mask)}
    (w : ∀ a ∈ T, a.2 ∈ inputs ∨ a.2 &&& in12 = 0)
    (h : (Exterior.labels F).map out46A ⊆ Innovations.sums (((T.map Prod.snd) ++ skipped F).map out46A)) :
    7 + (T.filter touching1or2).length + (F.filter Exterior.allExt).length ≤
      T.length + (F.filter Seventh.incoming).length := by
  obtain ⟨sz,out,vis,nd⟩ := selectedSpec
  have v : sums (selected46.map out46A) ⊆ sums ((Exterior.labels F).map out46A) := by
    apply Innovations.included
    intro x m
    obtain ⟨y,j,rfl⟩ := List.mem_map.mp m
    exact support46 p.ok.1 (p.ok.2 _ (out j)) (by simpa using List.all_eq_true.mp vis _ j)
  have s : sums ((Exterior.labels F).map out46A) ⊆ sums (((T.map Prod.snd) ++ skipped F).map out46A) := by
    exact Innovations.included (fun _ m => h m)
  have a := Sharing.length_le nd (fun _ m => outside46 w (s (v m)))
  rw [Innovations.sumsize,Innovations.sumsize,List.length_map,List.length_map,List.length_append,List.length_map,sz] at a
  have b := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp a
  have split (L : List (Nib × Mask)) :
      (L.filter cold).length + (L.filter touching1or2).length = L.length := by
    unfold cold
    induction L with
    | nil => rfl
    | cons c xs ih =>
      rw [List.filter_cons,List.filter_cons]
      cases e : touching1or2 c <;> simp only [Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons] <;> omega
  have := split T
  have := skippedLength F
  omega

end MC.Cut.Strip.Fold.Triad.TwoHoles
