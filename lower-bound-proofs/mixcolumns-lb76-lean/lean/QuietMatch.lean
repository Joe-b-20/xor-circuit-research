import QuietLinear
import SoloBill
import LightSix

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Core.Trim
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask} {h : Bool}

private def scope (h : Bool) (x : Mask) : Prop :=
  if h then seeAt 6 x = x else Triple.quiet x

private def wanted (h : Bool) := if h then loc6 else extra false
private def stock (F : List Gate) (h : Bool) :=
  (F.filter fun g => wanted h g && usedAt F (target h) (val g)).map val

private theorem nearby (m : scope h x) : Triple.quiet x := by
  cases h
  · exact m
  change x &&& Lens.window 6 = x at m
  have o : Lens.window 6 &&& (stripe 0 ||| stripe 3 ||| stripe 7) = 0 := by decide
  simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',
    bne_eq_false_iff_eq,beq_iff_eq]
  bv_decide

private theorem rowReady (m : x ∈ rows h) : scope h x ∧ x &&& stripe (side h) ≠ 0 := by
  cases h
  · change Triple.quiet x ∧ x &&& stripe 4 ≠ 0
    exact of_decide_eq_true (List.all_eq_true.mp (show (rows false).all
      (fun a => decide (Triple.quiet a ∧ a &&& stripe 4 ≠ 0)) by native_decide) _ m)
  change seeAt 6 x = x ∧ x &&& stripe 6 ≠ 0
  exact of_decide_eq_true (List.all_eq_true.mp (show (rows true).all
      (fun a => decide (seeAt 6 a = a ∧ a &&& stripe 6 ≠ 0)) by native_decide) _ m)

private theorem viaGate (p : Valid F) (m : x ∈ rows h) :
    ∃ g ∈ F, val g = x ∧ usedAt F (target h) (val g) := by
  have u : ∃ g ∈ F, val g = x := by
    cases h
    · exact Fifth.hasGate p m
    exact Six.hasGate p m
  obtain ⟨g,k,rfl⟩ := u
  exact ⟨g,k,rfl,Routes.selected m⟩

private theorem regStock (m : x ∈ stock F h) :
    ∃ g ∈ F, val g = x ∧ usedAt F (target h) (val g) ∧ scope h (val g) ∧ Physical.active (side h) g := by
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,n⟩ := List.mem_filter.mp u
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp n
  refine ⟨g,k,rfl,b,?_⟩
  cases h
  · exact (Bool.and_eq_true_iff.mp (show extra false g from a)).1 |> Bool.and_eq_true_iff.mp
  obtain ⟨e,l⟩ := Bool.and_eq_true_iff.mp (show loc6 g from a)
  exact ⟨beq_iff_eq.mp l,(Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp e).1).2⟩

private theorem stockParent (u : x ∈ wires F) (m : usedAt F (target h) x) (q : scope h x) :
    MC.QuietGifts.ready h (image h x) ∨ x ∈ rows h ++ stock F h := by
  by_cases r : x ∈ rows h
  · exact .inr (List.mem_append.mpr (.inl r))
  by_cases e : x &&& stripe (side h) = 0
  · left
    cases h <;> unfold side at e <;> unfold MC.QuietGifts.ready image target nib <;> unfold stripe at e <;>
      simp only [Bool.false_eq_true,if_false,if_true] at * <;> bv_decide
  rcases List.mem_append.mp u with v|v
  · obtain ⟨g,k,rfl⟩ := List.mem_map.mp v
    have a : extra h g := Bool.and_eq_true_iff.mpr
      ⟨Bool.and_eq_true_iff.mpr ⟨nearby q,bne_iff_ne.mpr e⟩,by simpa using r⟩
    have b : wanted h g := by
      cases h
      · exact a
      exact Bool.and_eq_true_iff.mpr ⟨a,beq_iff_eq.mpr q⟩
    exact .inr (List.mem_append.mpr (.inr (List.mem_map_of_mem
      (List.mem_filter.mpr ⟨k,Bool.and_eq_true_iff.mpr ⟨b,m⟩⟩))))
  exact .inl (of_decide_eq_true (List.all_eq_true.mp (show inputs.all
    (fun a => decide (MC.QuietGifts.ready h (image h a))) by cases h <;> native_decide) _ v))

private theorem tick (p : Valid F) {L : List Nat}
    (l : L.length < 16) (m : L = (rows h ++ stock F h).map (stamp F)) (k : g ∈ F)
    (s : usedAt F (target h) (val g)) (a : scope h g.1 ∧ scope h g.2) :
    let mark := fun x => (image h x, MC.QuietGifts.clock L (stamp F x))
    MC.QuietGifts.can h ((rows h).map mark ++ (stock F h).map mark) (mark (val g)) := by
  intro mark
  have canRead (x : Mask) (u : x ∈ wires F) (z : usedAt F (target h) x) (w : scope h x)
      (t : stamp F x < stamp F (val g)) :
      MC.QuietGifts.permit h ((rows h).map mark ++ (stock F h).map mark) (mark (val g)) (image h x) := by
    rcases stockParent u z w with v|v
    · exact .inl v
    right;rw [←List.map_append]
    exact ⟨mark x,List.mem_map_of_mem v,
      MC.QuietGifts.early L l (by rw [m];exact List.mem_map_of_mem v) t,rfl⟩
  obtain ⟨e,f⟩ := p.closed _ k _ (show target h ∈ positions by cases h <;> decide) s
  obtain ⟨u,v⟩ := stampEarly p.ok.1 p.fr k
  obtain ⟨i,j⟩ := Flow.parents p k
  apply MC.QuietGifts.realize (canRead _ i e a.1 u) (canRead _ j f a.2 v)
  change image h (val g) = image h g.1 ^^^ image h g.2
  unfold image val;rw [nibXor,nibXor,BitVec.xor_append]

private theorem schedule (p : Valid F) (h strong : Bool) (d : Gate)
    (one : ∀ g ∈ F, usedAt F (target h) (val g) → scope h (val g) →
      (¬(scope h g.1 ∧ scope h g.2)) → g = d)
    (tight : strong → ∀ g ∈ F, usedAt F (target h) (val g) → scope h (val g) →
      Physical.active (side h) g → (¬(scope h g.1 ∧ scope h g.2)) →
      val g ∉ rows h ∧ (h = false ∨ MC.QuietGifts.light (image h (val g)))) :
    MC.QuietGifts.floor h strong ≤ (F.filter (wanted h)).length := by
  have le : (stock F h).length ≤ (F.filter (wanted h)).length := by
    unfold stock;rw [List.length_map]
    exact Flow.countMono (fun _ a => (Bool.and_eq_true_iff.mp a).1)
  apply Nat.le_trans _ le
  apply Nat.le_of_not_gt;intro w
  let L := (rows h ++ stock F h).map (stamp F)
  have l : L.length < 16 := by
    simp only [L,List.length_map,List.length_append,show (rows h).length = 4 by cases h <;> decide]
    have b : MC.QuietGifts.floor h strong ≤ 5 := by cases h <;> cases strong <;> decide
    omega
  let mark := fun x => (image h x, MC.QuietGifts.clock L (stamp F x))
  have v : ((rows h).map mark).map Prod.fst = MC.QuietGifts.targets := by
    rw [List.map_map];change (rows h).map (image h) = MC.QuietGifts.targets
    cases h <;> native_decide
  have run : MC.QuietGifts.run h strong (image h (val d)) ((rows h).map mark) ((stock F h).map mark) := by
    constructor
    · intro t u
      obtain ⟨x,m,rfl⟩ := List.mem_map.mp u
      obtain ⟨g,k,rfl,s⟩ := viaGate p m
      by_cases a : scope h g.1 ∧ scope h g.2
      · exact .inr (tick p l rfl k s a)
      obtain ⟨q,b⟩ := rowReady m
      have e := one g k s q a
      left;refine ⟨?_,by rw [e]⟩
      cases hh : strong
      · rfl
      exact False.elim ((tight hh g k s q (bne_iff_ne.mpr b) a).1 m)
    intro t u
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp u
    obtain ⟨g,k,rfl,s,q,b⟩ := regStock m
    by_cases a : scope h g.1 ∧ scope h g.2
    · exact .inr (tick p l rfl k s a)
    have e := one g k s q a
    left;rw [←e];refine ⟨rfl,?_⟩
    by_cases z : strong = true
    · exact (tight z g k s q b a).2.imp_right Or.inr
    exact .inr (.inl (by cases strong <;> simp_all))
  have r := MC.QuietGifts.runLength run v
  rw [List.length_map] at r
  omega

private theorem oneFive (p : Valid F) (m : 5 ∈ affected F) (z : 5 ∉ branchBlocks F) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F 5 (val g) → scope false (val g) →
      (¬(scope false g.1 ∧ scope false g.2)) → g = d := by
  obtain ⟨d,t⟩ := uniqueQuiet p 5 (by decide) m z
  exact ⟨d,fun g u a q k => t g u a q (by change ¬(Triple.quiet g.1 ∧ Triple.quiet g.2) at k;grind)⟩

private theorem oneSix (p : Valid F) (m : 6 ∈ affected F) (z : 6 ∉ branchBlocks F) :
    ∃ d : Gate, ∀ g ∈ F, usedAt F 6 (val g) → scope true (val g) →
      (¬(scope true g.1 ∧ scope true g.2)) → g = d ∧ (g.1 &&& ~~~(Lens.window 6)) ∈ stage F := by
  obtain ⟨d,t⟩ := uniqueVisible p 6 (by decide) m z
  exact ⟨d,fun g u a q k => t g u a (nearby q) q (by
    change ¬(seeAt 6 g.1 = g.1 ∧ seeAt 6 g.2 = g.2) at k;grind)⟩

theorem weak5 (p : Valid F) (m : 5 ∈ affected F) (z : 5 ∉ branchBlocks F) :
    3 ≤ (F.filter (extra false)).length := by
  obtain ⟨d,t⟩ := oneFive p m z
  exact schedule p false false d t (by simp)

theorem weak6 (p : Valid F) (m : 6 ∈ affected F) (z : 6 ∉ branchBlocks F) :
    4 ≤ (F.filter loc6).length := by
  obtain ⟨d,t⟩ := oneSix p m z
  exact schedule p true false d (fun g u a q k => (t g u a q k).1) (by simp)

theorem strong5 (p : Valid F) (m : 5 ∈ affected F) (z : 5 ∉ branchBlocks F)
    (r : ∀ g ∈ F, val g ∈ rows false → Triple.quiet g.1 ∧ Triple.quiet g.2) :
    4 ≤ (F.filter (extra false)).length := by
  obtain ⟨d,t⟩ := oneFive p m z
  exact schedule p false true d t (fun _ g u _ _ _ k => ⟨fun o => k (r g u o),.inl rfl⟩)

theorem strong6 (p : Valid F) (m : 6 ∈ affected F) (z : 6 ∉ branchBlocks F)
    (r : ∀ g ∈ F, usedAt F 6 (val g) → Triple.quiet (val g) → Physical.active 6 g →
      seeAt 6 (val g) = val g → (seeAt 6 g.1 ≠ g.1 ∨ seeAt 6 g.2 ≠ g.2) →
      (g.1 &&& ~~~(Lens.window 6)) ∈ stage F → Light6 (val g)) :
    5 ≤ (F.filter loc6).length := by
  obtain ⟨d,t⟩ := oneSix p m z
  apply schedule p true true d (fun g u a q k => (t g u a q k).1)
  intro _ g u a q act k
  have o := r g u a (nearby q) act q (by
    change ¬(seeAt 6 g.1 = g.1 ∧ seeAt 6 g.2 = g.2) at k;grind) (t g u a q k).2
  refine ⟨?_,.inr o⟩
  intro h
  have s : image true (val g) ∈ MC.QuietGifts.targets := by
    rw [←show (rows true).map (image true) = MC.QuietGifts.targets by native_decide]
    exact List.mem_map_of_mem h
  have n : ¬ MC.QuietGifts.light (image true (val g)) := by
    generalize image true (val g) = v at *
    simp only [MC.QuietGifts.targets,List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl|rfl|rfl|rfl <;> unfold MC.QuietGifts.light <;> decide
  exact n o

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
