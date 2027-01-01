import Matching
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

/-- A collected mask is either computed or passed through alone. -/
theorem mergeRoot (v : Mask) (Q : Board) (us : Word) (hp : 0 < us.length) :
    ∃ r ds s, ds.length + 1 = us.length ∧
      Exchange (bundle v us ++ Q) ((v,r)::Q) [] ds 0 s ∧
      (∃ V, Flow (bundle v us ++ Q) ((v,r)::Q) [] ds [] V) ∧
      (r ∈ ds.map val ∨ us = [r]) := by
  match us with
  | [] => simp at hp
  | [r] => exact ⟨r,[],0,rfl,triv _,⟨[],Flow.perm (.refl _)⟩,Or.inr rfl⟩
  | a::b::xs =>
    obtain ⟨r,ds,s,n,t,⟨V,f⟩,k⟩ := mergeRoot v Q ((a ^^^ b)::xs) (by simp)
    have u := (merge v a b (bundle v xs ++ Q)).next t
    refine ⟨r,ds++[(a,b)],_,?_,u,⟨V++[v],(traceMerge v a b (bundle v xs ++ Q)).next f⟩,.inl ?_⟩
    · simp at n ⊢;omega
    rw [List.map_append]
    rcases k with i|e
    · exact List.mem_append.mpr (.inl i)
    have eq := (List.cons.inj e).1
    exact List.mem_append.mpr (.inr (List.mem_singleton.mpr eq.symm))
termination_by us.length
decreasing_by simp

def Direct (A : Board) (gs : List Gate) (r : Mask) :=
  ∃ x, (x,r) ∈ A ∧ (primary A).count x + (uses gs).count x = 1

variable {A Q : Board} {g : Gate} {gs : List Gate} {xs : Word} {r y : Mask}

theorem rootSource (wf : wellFormed (g::gs)) (fr : Fresh (g::gs))
    (h : A.Perm (bundle (val g) [r] ++ Q)) (rest : ∀ w ∈ Q, w.1 ≠ val g) :
    Direct A (g::gs) r := by
  refine ⟨val g,h.mem_iff.mpr List.mem_cons_self,?_⟩
  have off : val g ∉ uses (g::gs) := by
    intro i
    obtain ⟨⟨ma,mb⟩,w⟩ := wf_cons.mp wf
    apply fr.1
    rw [uses,List.flatMap_cons] at i
    rcases List.mem_append.mp i with j|j
    · simp at j
      rcases j with e|e
      · exact e.symm ▸ ma
      exact e.symm ▸ mb
    exact usedWire w j
  have nx : val g ∉ primary Q := by
    intro m
    obtain ⟨p,k,i⟩ := List.mem_map.mp m
    exact rest p k i
  rw [List.count_eq_zero_of_not_mem off,primary,(h.map Prod.fst).count_eq]
  change ((val g)::primary Q).count (val g) + 0 = 1
  simp [List.count_eq_zero_of_not_mem nx]

theorem carrySource (h : A.Perm (bundle (val g) xs ++ Q)) (rest : ∀ w ∈ Q, w.1 ≠ val g)
    (ne : y ≠ r) (k : Direct ((g.1,r)::(g.2,r)::Q) gs y) : Direct A (g::gs) y := by
  obtain ⟨x,m,e⟩ := k
  have q : (x,y) ∈ Q := by simpa [ne] using m
  have diff : x ≠ val g := rest _ q
  have no : x ∉ primary (bundle (val g) xs) := by
    intro m
    obtain ⟨p,i,rfl⟩ := List.mem_map.mp m
    exact diff (bundle_fst i).1
  refine ⟨x,h.mem_iff.mpr (List.mem_append.mpr (.inr q)),?_⟩
  unfold primary at no
  rw [primary,(h.map Prod.fst).count_eq,List.map_append,List.count_append,
      List.count_eq_zero_of_not_mem no]
  simp only [primary,List.map_cons,List.count_cons,uses,List.flatMap_cons,List.count_append,List.count_nil] at e ⊢
  omega

/-- A mask attached to a gate by reversal must be a computed mask of
the reversed circuit or come straight from a terminal of multiplicity one. -/
theorem routed (gs : List Gate) (A : Board)
    (wf : wellFormed gs) (fr : Fresh gs) (on : onWires A (wires gs)) :
    ∃ B ds u w, Exchange A B gs ds u w ∧ onWires B inputs ∧
      ds.length + B.length ≤ gs.length + A.length ∧
      (ds.length + B.length = gs.length + A.length →
        ∃ U V, Flow A B gs ds U V ∧ ∀ y ∈ U, y ∈ ds.map val ∨ Direct A gs y) := by
  induction gs generalizing A with
  | nil => exact ⟨A,[],0,0,triv A,on,Nat.le_refl _,fun _ => ⟨[],[],Flow.perm (.refl _),by simp⟩⟩
  | cons g gs ih =>
    obtain ⟨⟨ha,hb⟩,wf⟩ := wf_cons.mp wf
    obtain ⟨fresh,fr⟩ := fr
    obtain ⟨xs,Q,h,rest⟩ := divide (val g) A
    have len := h.length_eq
    rw [List.length_append,bundle,List.length_map] at len
    have onQ : onWires Q (wires gs) := by
      intro w mw
      have z := on w (h.mem_iff.mpr (List.mem_append.mpr (.inr mw)))
      exact (List.mem_cons.mp z).resolve_left (rest _ mw)
    by_cases pos : 0 < xs.length
    · obtain ⟨r,L,s,n,p,⟨V,fl⟩,root⟩ := mergeRoot (val g) Q xs pos
      have first := (p.before h).next (separate g.1 g.2 r Q)
      have nxt : onWires ((g.1,r)::(g.2,r)::Q) (wires gs) := by
        intro w m
        rcases List.mem_cons.mp m with rfl|m
        · exact ha
        rcases List.mem_cons.mp m with rfl|m
        · exact hb
        exact onQ w m
      obtain ⟨B,ds,u,w,m,b,j,hist⟩ := ih _ wf fr nxt
      have step := first.next m
      simp only [List.nil_append] at step
      refine ⟨B,ds++L,_,_,step,b,?_,?_⟩
      · simp only [List.length_cons,List.length_append] at *;omega
      intro eq
      obtain ⟨U,W,tail,prev⟩ := hist (by simp only [List.length_cons,List.length_append] at *;omega)
      have firstFlow := (fl.before h).next (traceSplit g.1 g.2 r Q)
      have allFlow := firstFlow.next tail
      simp only [List.nil_append] at allFlow
      refine ⟨_,_,allFlow,?_⟩
      intro y my
      rw [List.map_append,List.mem_append]
      by_cases ne : y = r
      · subst y
        rcases root with i|e
        · exact .inl (.inr i)
        subst xs
        exact .inr (rootSource (wf_cons.mpr ⟨⟨ha,hb⟩,wf⟩) ⟨fresh,fr⟩ h rest)
      rcases prev y ((List.mem_cons.mp my).resolve_left ne) with i|d
      · exact .inl (.inl i)
      exact .inr (carrySource h rest ne d)
    have no := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_not_pos pos)
    subst xs
    have perm : A.Perm Q := h
    obtain ⟨B,ds,u,w,m,b,j,_⟩ := ih _ wf fr onQ
    have s := ((drop g Q).before perm).next m
    refine ⟨B,_,_,_,s,b,?_,?_⟩
    · simp only [List.length_append,List.length_nil,List.length_cons] at *;omega
    intro eq;simp only [List.length_append,List.length_nil,List.length_cons] at *;omega

end MC.Matching
