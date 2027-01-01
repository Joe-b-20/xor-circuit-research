import CutPenalty
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2400000
set_option maxRecDepth 6800
variable {F T : List Gate} {U I : Word} {tag : Gate → Mask}

def singleLane (x : Mask) := positions.all (fun i => nib i x == 0 || (x &&& stripe i) == x)
theorem singleOK {x : Mask} (h : singleLane x) : Pure x := by
  intro i m n
  exact beq_iff_eq.mp ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp h _ m)).resolve_left
    fun q => n (beq_iff_eq.mp q))

/-- Keep exactly the gates with single-position value and retained parents. -/
def keepGate (I : Word) (g : Gate) := singleLane (val g) && I.contains g.1 && I.contains g.2
def stage : List Gate → Word
  | [] => inputs
  | g::F => let I := stage F
            if keepGate I g then val g::I else I

theorem stageInfo (fr : Fresh F) :
    inputs ⊆ stage F ∧ stage F ⊆ wires F ∧ (∀ x ∈ stage F, Pure x) ∧ Sealed (stage F) F ∧
    total (stage F) ≤ (F.filter (fun g => (stage F).contains (val g))).length := by
  induction F with
  | nil => exact ⟨List.Subset.refl _,List.Subset.refl _,pureInputs,fun _ m => by contradiction,
      by change total inputs ≤ 0;native_decide⟩
  | cons g F ih =>
    obtain ⟨a,b,p,s,t⟩ := ih fr.2
    have n : val g ∉ stage F := fun m => fr.1 (b m)
    rw [stage]
    split
    next h =>
      obtain ⟨u,r⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨v,l⟩ := Bool.and_eq_true_iff.mp u
      have x := List.contains_iff_mem.mp l
      have y := List.contains_iff_mem.mp r
      refine ⟨fun _ m => List.mem_cons_of_mem _ (a m),?_,?_,?_,?_⟩
      · intro z m
        rcases List.mem_cons.mp m with rfl|k
        · exact List.mem_cons_self
        exact List.mem_cons_of_mem _ (b k)
      · intro z m
        rcases List.mem_cons.mp m with rfl|k
        · exact singleOK v
        exact p _ k
      · intro j m q
        rcases List.mem_cons.mp m with rfl|k
        · exact ⟨List.mem_cons_of_mem _ x,List.mem_cons_of_mem _ y⟩
        have o := (List.mem_cons.mp q).resolve_left
          (fun eq => fr.1 (eq ▸ tailVal (List.mem_map_of_mem k)))
        exact ⟨List.mem_cons_of_mem _ (s _ k o).1,List.mem_cons_of_mem _ (s _ k o).2⟩
      have d : total (val g::stage F) ≤ weight (val g) + total (stage F) :=
        sumTwo _ _ _ _ (fun i _ => tick (g:=g) x y i)
      have e := onlyOne (singleOK v)
      have z : F.filter (fun j => (val g::stage F).contains (val j)) =
          F.filter (fun j => (stage F).contains (val j)) := by
        apply List.filter_congr;intro j m
        have o : val j ≠ val g := fun eq => fr.1 (eq ▸ tailVal (List.mem_map_of_mem m))
        simp [o]
      rw [List.filter_cons,if_pos (List.contains_iff_mem.mpr List.mem_cons_self),List.length_cons,z]
      omega
    refine ⟨a,fun _ m => List.mem_cons_of_mem _ (b m),p,?_,?_⟩
    · intro j m q
      rcases List.mem_cons.mp m with rfl|u
      · exact (n q).elim
      exact s _ u q
    rw [List.filter_cons,if_neg (fun h => n (List.contains_iff_mem.mp h))]
    exact t

def spill (I : Word) (F : List Gate) (tag : Gate → Mask) :=
  ((F.filter (fun g => !I.contains (val g))).map fun g => weight (tag g) - 1).sum

theorem tally (I : Word) (tag : Gate → Mask) (F : List Gate) :
    (F.filter (fun g => I.contains (val g))).length +
    (positions.map (portion I tag F)).sum ≤ F.length + spill I F tag := by
  induction F with
  | nil => exact Nat.le_refl 0
  | cons g F ih =>
    have d : (positions.map (portion I tag (g::F))).sum ≤
        (if I.contains (val g) then 0 else weight (tag g)) + (positions.map (portion I tag F)).sum := by
      by_cases c : I.contains (val g) = true
      · have q : portion I tag (g::F) = portion I tag F := by
          funext i;simp [portion,pay,List.contains_iff_mem.mp c]
        rw [q,if_pos c,Nat.zero_add];exact Nat.le_refl _
      rw [if_neg c]
      apply sumTwo
      intro i _
      simp only [portion,List.filter_cons,pay,Bool.eq_false_iff.mpr c,Bool.not_false,Bool.true_and,
        onSite,bne_iff_ne,indicator]
      split <;> simp [Nat.add_comm]
    unfold spill at *
    rw [List.filter_cons,List.length_cons]
    rw [List.filter_cons]
    cases h : I.contains (val g) <;> simp only [h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      if_true,if_false,List.length_cons,List.map_cons,List.sum_cons] at * <;> omega

theorem mixed89 (p : Duality false F T U) (eq : U = F.map tag) :
    89 + discount (stage F) F tag ≤ F.length + spill (stage F) F tag := by
  obtain ⟨a,_,q,s,t⟩ := stageInfo p.fr
  have u := pay89 p eq a s q
  have v := tally (stage F) tag F
  omega
#print axioms MC.Cut.mixed89
end MC.Cut
