import MultiActive
import BeltExact
import WrapWinner

namespace MC.Cut.Strip.Fold.Triad.Multi
open MC.Short MC.Sharing MC.Reverse MC.Footprint
open Routes Physical
set_option maxHeartbeats 1700000
set_option maxRecDepth 16000
variable {F : List Gate} {i : Nat}

theorem wrapReach (p : Computes F) :
    ∀ t ∈ Wrap.targets, Wrap.Reach (helpers F 7) t := by
  change ∀ t ∈ goals 7, Wrap.Reach (helpers F 7) t
  apply projected p (by decide)
  · exact fun _ m => .base m
  intro g m a b
  rw [byteVal]
  apply Wrap.Reach.step a b
  rw [←byteVal]
  by_cases w : byte 7 (val g) ∈ goals 7
  · exact .inl w
  · exact .inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,m,rfl⟩,decide_eq_true w⟩)

def need (i : Nat) := if i = 7 then 21 else 18

theorem firstCost (p : Computes F) (s : i ∈ positions) :
    need i ≤ (F.filter (both i)).length := by
  have h := count p s
  by_cases e : i = 7
  · subst i
    have := Wrap.lower _ (wrapReach p)
    rw [show (goals 7).length = 16 by decide] at h
    change 21 ≤ _
    omega
  have := MC.Belt.lower _ (reachable p s e)
  rw [show (goals i).length = 12 by rw [goals,if_neg e];rfl] at h
  rw [need,if_neg e]
  omega

def involved (i : Nat) (g : Gate) := val g &&& belt i != 0

theorem pair_eq (i : Nat) : involved i = activePair i ((i+1)%8) := by
  funext g
  apply Bool.eq_iff_iff.mpr
  simp only [involved,activePair,Physical.active,Bool.or_eq_true,bne_iff_ne,belt]
  bv_decide

theorem separated (F : List Gate) (i : Nat) :
    (F.filter (both i)).length + (F.filter (joining F i)).length ≤ (F.filter (involved i)).length := by
  suffices ∀ G : List Gate, (G.filter (both i)).length +
      (G.filter (joining F i)).length ≤ (G.filter (involved i)).length from this F
  intro G
  induction G with
  | nil => simp
  | cons g G ih =>
    have a : both i g → involved i g := by
      intro q
      exact bne_iff_ne.mpr (of_decide_eq_true (Bool.and_eq_true_iff.mp q).2)
    have b : joining F i g → involved i g := by
      intro q
      exact bne_iff_ne.mpr (of_decide_eq_true q).2.1
    have d : both i g → joining F i g → False := by
      intro x y
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp x).1
      have l : g.1 &&& belt i ≠ 0 := of_decide_eq_true u
      have r : g.2 &&& belt i ≠ 0 := of_decide_eq_true v
      exact (of_decide_eq_true y).1.elim l r
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    grind only [List.length_cons]

def requirement (i : Nat) := need i + rank i

theorem adjacent (p : Valid F) (s : i ∈ positions) :
    requirement i ≤ (F.filter (involved i)).length :=
  Nat.le_trans (Nat.add_le_add (firstCost p.ok s) (joins p s)) (separated F i)

theorem twentyFive (p : Valid F) : 25 ≤ (F.filter (activePair 5 6)).length := by
  have v := adjacent (i:=5) p (by decide)
  rw [pair_eq] at v
  exact v

/-- Position i counts once per gate whose value contains a bit in
    stripe i or its cyclic successor. These incidence counts may overlap. -/
def incidences (F : List Gate) :=
  (positions.map (fun i => (F.filter (involved i)).length)).sum

theorem pairTable :
    positions.map requirement = [25,25,28,28,25,25,37,36] := by decide

theorem incidenceBound (p : Valid F) : 229 ≤ incidences F := by
  have h : ∀ L : List Nat, L ⊆ positions →
      (L.map requirement).sum ≤ (L.map (fun i => (F.filter (involved i)).length)).sum := by
    intro L
    induction L with
    | nil => simp
    | cons j L ih =>
      intro u
      obtain ⟨s,b⟩ := List.cons_subset.mp u
      exact Nat.add_le_add (adjacent p s) (ih b)
  have b := h positions (List.Subset.refl _)
  rw [pairTable] at b
  exact b
#print axioms firstCost
#print axioms incidenceBound
end MC.Cut.Strip.Fold.Triad.Multi
