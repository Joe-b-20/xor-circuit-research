import CutRerun
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2100000
set_option maxRecDepth 7000
variable {F T : List Gate} {U I : Word} {tag : Gate → Mask} {j : Nat}

def dead (I : Word) (F : List Gate) (tag : Gate → Mask) (j : Nat) (x : Mask) :=
  !I.contains x && F.any (fun g => val g == x && !onSite j (tag g))
def saved (I : Word) (F : List Gate) (tag : Gate → Mask) (j : Nat) (g : Gate) :=
  pay I tag j g && (dead I F tag j g.1 || dead I F tag j g.2)
def saving (I : Word) (F : List Gate) (tag : Gate → Mask) (j : Nat) :=
  (F.filter (saved I F tag j)).length
def discount (I : Word) (F : List Gate) (tag : Gate → Mask) :=
  (positions.map (saving I F tag)).sum

theorem disjoint {α : Type} (f g h : α → Bool) (A : List α)
    (u : ∀ x, f x → h x) (v : ∀ x, g x → h x) (w : ∀ x, f x → g x → False) :
    (A.filter f).length + (A.filter g).length ≤ (A.filter h).length := by
  induction A with
  | nil => simp
  | cons x A ih =>
    specialize u x;specialize v x;specialize w x
    simp only [List.filter_cons]
    generalize f x = p at *;generalize g x = q at *;generalize h x = r at *
    cases p <;> cases q <;> cases r <;> simp_all <;> omega

theorem usable (p : Duality false F T U) (eq : U = F.map tag)
    (inc : inputs ⊆ I) (k : Sealed I F) (s : j ∈ positions) :
    ∃ Q : List Gate, containsAll (0::I) Q ∧ primary (col j) ⊆ Q.map val ++ (0::I) ∧
      Q.length + saving I F tag j ≤ portion I tag F j := by
  obtain ⟨a,Q,r,l,b,w,n,t⟩ := rerun p.ok.1 p.fr inc k tag j
  have z : ∀ x ∈ inputs, a x = x := fun x m => b x (List.mem_append.mpr (.inr m)) (inc m)
  have dest : ∀ x ∈ primary (col j), x ∈ wires F := by
    rw [(named j s).1]
    intro x m
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
    exact p.ok.2 ((named j s).2 i u).1
  have zero (x) (h : dead I F tag j x) : a x = 0 := by
    obtain ⟨q,u⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨g,m,d⟩ := List.any_eq_true.mp u
    obtain ⟨e,c⟩ := Bool.and_eq_true_iff.mp d
    rw [← beq_iff_eq.mp e] at q ⊢
    exact n g m (by simpa using q) (by simpa using c)
  refine ⟨Q,r,fun {x} m => by
    have l1 := l x (dest x m)
    rw [unchanged p eq s z w _ m] at l1
    exact l1,?_⟩
  rw [t]
  apply disjoint
  · exact fun _ h => (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  · exact fun _ h => (Bool.and_eq_true_iff.mp h).1
  intro g u v
  obtain ⟨f,e⟩ := Bool.and_eq_true_iff.mp u
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp v).2 with d|d
  · exact bne_iff_ne.mp (Bool.and_eq_true_iff.mp f).2 (zero _ d)
  exact bne_iff_ne.mp e (zero _ d)

theorem pay89 (p : Duality false F T U) (eq : U = F.map tag)
    (inc : inputs ⊆ I) (k : Sealed I F) (pure : ∀ x ∈ I, Pure x) :
    89 + discount I F tag ≤ total I + (positions.map (portion I tag F)).sum := by
  have step (j) (s : j ∈ positions) :
      needed j + saving I F tag j ≤ leftFee I j + (portion I tag F j + 4) := by
    obtain ⟨Q,r,l,v⟩ := usable p eq inc k s
    have a : ∀ x ∈ (0 : Mask)::I, Pure x := by
      intro x m;rcases List.mem_cons.mp m with rfl|q
      · exact fun i _ u => (u (nib0 i)).elim
      exact pure _ q
    have c := column s a r l
    have d : leftFee (0::I) j = leftFee I j := by
      have e (i) : book i (0::I) = book i I := by
        change flag (nib i 0) ||| book i I = _
        rw [show nib i 0 = 0 from nib0 i,show flag 0 = 0 by decide];simp
      unfold leftFee;rw [e,e]
    rw [d] at c;omega
  have join (s : List Nat) (h : s ⊆ positions) :
      (s.map needed).sum + (s.map (saving I F tag)).sum ≤
      (s.map (leftFee I)).sum + (s.map (portion I tag F)).sum + 4*s.length := by
    induction s with
    | nil => simp
    | cons j s ih =>
      obtain ⟨a,b⟩ := List.cons_subset.mp h
      have c := ih b;have e := step _ a
      simp only [List.map_cons,List.sum_cons,List.length_cons];omega
  have a := join positions (List.Subset.refl _)
  have b := fees I
  rw [show (positions.map needed).sum = 121 by native_decide,show positions.length = 8 by decide] at a
  unfold discount;omega
#print axioms MC.Cut.pay89
end MC.Cut
