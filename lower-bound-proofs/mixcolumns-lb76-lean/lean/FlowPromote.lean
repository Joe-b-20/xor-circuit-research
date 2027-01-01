import FlowPool
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {H : List Gate} {f : Ink}

theorem newly (n : x ∉ stage H) (a : paid F f i g) (e : f i (val g) = x) :
    (i,g) ∈ (slots F).filter (added F H f x) := by
  apply List.mem_filter.mpr;refine ⟨slot a.1 a.2.1,?_⟩
  have u := a.2.2
  simp only [active,tax,Bool.and_eq_true] at u
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr
    ⟨Bool.and_eq_true_iff.mpr ⟨by simpa only [Bool.and_eq_true] using u.1.1,by simp [e,n]⟩,u.2⟩,beq_iff_eq.mpr e⟩

theorem twiceNew (F H : List Gate) (f : Ink) (n : x ∉ stage H) (d : Duplicate F f x) :
    2 ≤ ((slots F).filter (added F H f x)).length := by
  obtain ⟨i,h,j,k,m,t,y,l,r⟩ := d
  have b : [(i,h),(j,k)].Nodup := List.nodup_cons.mpr
    ⟨fun e => y (List.mem_singleton.mp e),by simp⟩
  apply subLen b
  intro z u
  rcases List.mem_cons.mp u with rfl|v
  · exact newly n m l
  rw [List.mem_singleton.mp v];exact newly n t r

theorem keptStep (H : List Gate) (u : stage H = wires H) :
    kept H = H.length := by
  have e : H.filter (fun g => (stage H).contains (val g)) = H := by
    apply List.filter_eq_self.mpr;intro g m
    exact List.contains_iff_mem.mpr (by rw [u];exact tailVal (List.mem_map_of_mem m))
  rw [kept,e]

/-- Any paid value with a single-lane recipe from the current pool can
be promoted. The recipe may differ from its paid occurrences. -/
theorem promote (p : Pool F f H) (n : val k ∉ stage H)
    (c : keepGate (stage H) k) (a : paid F f i g) (e : f i (val g) = val k) :
    Pool F f (k::H) := by
  have b := increases f F H (g:=k) (by rw [stage,if_pos c])
  have m := List.length_pos_of_mem (newly n a e)
  have s : stage (k::H) = val k :: stage H := by rw [stage,if_pos c]
  have t : wires (k::H) = stage (k::H) := by rw [s,←p.full];rfl
  have z : kept (k::H) = kept H + 1 := by rw [keptStep _ t.symm,keptStep _ p.full.symm];rfl
  have W : wellFormed (k::H) := by
    obtain ⟨⟨_,l⟩,r⟩ := (show (singleLane (val k) ∧ k.1 ∈ stage H) ∧ k.2 ∈ stage H by
      simpa only [keepGate,Bool.and_eq_true,List.contains_iff_mem] using c)
    exact wf_cons.mpr ⟨by rw [p.full];exact ⟨l,r⟩,p.wf⟩
  have d := p.cost
  refine ⟨W,⟨by rwa [p.full],p.fr⟩,t,?_,by omega,?_⟩
  · intro y q;rw [s];exact List.mem_cons_of_mem _ (p.cover q)
  intro x l v
  rw [s] at l
  rcases List.mem_cons.mp l with rfl|l
  · have := twiceNew F H f n v;omega
  have := p.bonus x l v;omega

/-- Recursive closure using paid results and arbitrary single-position
recipes. No common gate order between different groups is required. -/
inductive Reach (F : List Gate) (f : Ink) : Mask → Prop
  | base {x} : x ∈ stage F → Reach F f x
  | more {k i g} : singleLane (val k) → Reach F f k.1 → Reach F f k.2 →
      paid F f i g → f i (val g) = val k → Reach F f (val k)

theorem install (d : Reach F f x) (p : Pool F f H) :
    ∃ G, Pool F f G ∧ stage H ⊆ stage G ∧ x ∈ stage G := by
  induction d generalizing H with
  | base m => exact ⟨H,p,List.Subset.refl _,p.cover m⟩
  | @more k i g s _ _ a e ih jh =>
    obtain ⟨L,b,l,q⟩ := ih p
    obtain ⟨M,c,r,z⟩ := jh b
    have d : stage H ⊆ stage M := fun _ m => r (l m)
    by_cases n : val k ∈ stage M
    · exact ⟨M,c,d,n⟩
    have y : keepGate (stage M) k := by simp [keepGate,s,r q,z]
    refine ⟨k::M,promote c n y a e,?_,?_⟩
    · rw [stage,if_pos y];exact fun _ m => List.mem_cons_of_mem _ (d m)
    rw [stage,if_pos y];exact List.mem_cons_self

theorem bonus (p : Valid F) (q : Legal F whole f)
    (d : Reach F f x) (u : Duplicate F f x) :
    89 + Lens.saving F (active F f) ≤ routedCost F := by
  obtain ⟨_,s⟩ := startPool p f
  obtain ⟨H,y,_,m⟩ := install d s
  have r : WithBase F H whole f := by
    refine ⟨?_,q.finish,q.handoff,?_⟩
    · intro i t a x j
      exact List.mem_cons.mpr ((List.mem_cons.mp (q.start i t a x j)).imp_right (fun z => y.cover z))
    intro g w i v a n b z
    exact q.equation _ w _ v a n (fun t => b (y.cover t)) z
  have := chargedCost p y.wf y.fr r
  have := y.bonus x m u;omega

#print axioms bonus

end
end MC.Cut.Strip.Flow
