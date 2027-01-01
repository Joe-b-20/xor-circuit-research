import StripBox
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2600000
set_option maxRecDepth 7200
variable {F T : List Gate} {U I : Word} {tag : Gate → Mask} {j : Nat}

def skip (I : Word) (F : List Gate) (tag : Gate → Mask) (j : Nat) (g : Gate) :=
  pay I tag j g && (box I j F).contains (val g)
def avoided (F : List Gate) (tag : Gate → Mask) (j : Nat) :=
  (F.filter (skip (stage F) F tag j)).length
def rebate (F : List Gate) (tag : Gate → Mask) (j : Nat) :=
  avoided F tag j + saving (box (stage F) j F) F tag j
def credit (F : List Gate) (tag : Gate → Mask) := (positions.map (rebate F tag)).sum
def unused (F : List Gate) :=
  (F.filter (fun g => (stage F).contains (val g))).length - (positions.map (feeAt (stage F))).sum

theorem savingBound (I : Word) (F : List Gate) (tag : Gate → Mask) (j : Nat) :
    portion (box I j F) tag F j + (F.filter (skip I F tag j)).length ≤ portion I tag F j := by
  apply disjoint
  · intro g m
    obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp m
    refine Bool.and_eq_true_iff.mpr ⟨?_,v⟩
    have k : val g ∉ box I j F := by simpa using u
    have z : val g ∉ I := fun a => k ((boxInfo I j F).1 a)
    simpa using z
  · exact fun _ m => (Bool.and_eq_true_iff.mp m).1
  intro g m h
  have u := (Bool.and_eq_true_iff.mp m).1
  rw [(Bool.and_eq_true_iff.mp h).2] at u
  contradiction

theorem runBound (h : j ∈ positions) (p : ∀ x ∈ I, Pure x) (F : List Gate)
    {Q : List Gate} (wf : containsAll (0::box I j F) Q)
    (out : primary (col j) ⊆ Q.map val ++ (0::box I j F)) :
    billAt j ≤ feeAt I j + Q.length + 4 := by
  have w : ∀ x ∈ (0 : Mask)::I, Pure x := by
    intro x m;rcases List.mem_cons.mp m with rfl|q
    · exact fun i _ u => (u (nib0 i)).elim
    exact p _ q
  have v : if dropHigh j then Permits (0::I) (0::box I j F) j else 0::box I j F = 0::I := by
    have a := (boxInfo I j F).2.1
    split at a
    next k =>
      rw [if_pos k];intro x m
      rcases List.mem_cons.mp m with rfl|u
      · exact .inl List.mem_cons_self
      exact (a _ u).imp_left (fun t => List.mem_cons_of_mem _ t)
    next k => rw [if_neg k,a]
  have c := segment h w v wf out
  have e (i) : book i (0::I) = book i I := by
    change flag (nib i 0) ||| book i I = _
    rw [show nib i 0 = 0 from nib0 i,show flag 0 = 0 by decide];simp
  unfold feeAt at *
  rw [e,e] at c
  exact c

theorem collect (fr : Fresh F) (tag : Gate → Mask)
    (h : ∀ j ∈ positions, billAt j + rebate F tag j ≤
        feeAt (stage F) j + portion (stage F) tag F j + 4) :
    83 + unused F + credit F tag ≤ F.length + spill (stage F) F tag := by
  have w := sum83 (stage F) _ _ h
  have x := Nat.le_trans (feesAt _) (stageInfo fr).2.2.2.2
  have z := tally (stage F) tag F
  unfold credit unused
  omega

/-- No condition on cancellations, depth, or helper sets. -/
theorem mixed83 (p : Duality false F T U) (eq : U = F.map tag) :
    83 + unused F + credit F tag ≤ F.length + spill (stage F) F tag := by
  obtain ⟨a,_,q,s,_⟩ := stageInfo p.fr
  apply collect p.fr
  intro j h
  obtain ⟨Q,w,o,v⟩ := usable p eq (a.trans (boxInfo _ j F).1) (sealBox p.fr s j) h
  have b := runBound h q F w o
  have e := savingBound (stage F) F tag j
  unfold rebate avoided;omega
#print axioms MC.Cut.Strip.mixed83
end MC.Cut.Strip
