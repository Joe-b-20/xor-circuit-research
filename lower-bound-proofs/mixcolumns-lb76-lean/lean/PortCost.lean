import PortFlow
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 1900000
set_option maxRecDepth 6500
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask} {x : Mask}
variable {α : Type} [DecidableEq α]

def tickets (C : Code α) (A : Board) := primary (A.filter fun e => C.lit e.2)

theorem single (C : Code α) (A : Board) (x : Mask) :
    ((tickets C A).count x = 0 → C.key (vector A x) = C.blank) ∧
    ((tickets C A).count x = 1 → C.key (vector A x) ≠ C.blank ∧
      ∃ y, (x,y) ∈ A ∧ C.key y = C.key (vector A x)) := by
  have z : C.key 0 = C.blank := by
    have l := (C.cancel 0 0).mpr rfl;simpa using l
  induction A with
  | nil => simp [tickets,primary,vector,Reverse.blank];exact z
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    rw [vecCons]
    have eq : (tickets C ((a,b)::A)).count x =
        (tickets C A).count x + (if a = x ∧ C.lit b then 1 else 0) := by
      by_cases i : C.lit b = true <;> simp [tickets,primary,i,List.count_cons]
    rw [eq]
    by_cases n : a = x
    · subst a
      have u : (unitV x b ⊕ₘ vector A) x = b ^^^ vector A x := by simp [addV,unitV]
      rw [u]
      by_cases r : C.lit b = true
      · rw [if_pos ⟨rfl,r⟩]
        refine ⟨by omega,fun i => ?_⟩
        have j : C.key (b ^^^ vector A x) = C.key b :=
          C.right (b,vector A x) (by simp only [Code.lit,ih.1 (by omega)];simp)
        rw [j]
        exact ⟨of_decide_eq_true r,b,List.mem_cons_self,rfl⟩
      have j : C.key (b ^^^ vector A x) = C.key (vector A x) :=
        C.left (b,vector A x) (Bool.eq_false_iff.mpr r)
      rw [j,if_neg (fun i => r i.2),Nat.add_zero]
      refine ⟨ih.1,fun i => ?_⟩
      obtain ⟨a,y,m,v⟩ := ih.2 i
      exact ⟨a,y,List.mem_cons_of_mem _ m,v⟩
    have e : (unitV a b ⊕ₘ vector A) x = vector A x := by simp [addV,unitV,n]
    rw [e,if_neg (fun i => n i.1),Nat.add_zero]
    refine ⟨ih.1,fun i => ?_⟩
    obtain ⟨r,y,m,v⟩ := ih.2 i
    exact ⟨r,y,List.mem_cons_of_mem _ m,v⟩

theorem ticketsInside (C : Code α) (p : Duality t F T U) (tag : Gate → Mask) :
    tickets C (demand t F tag) ⊆ wires F := by
  intro x m
  obtain ⟨q,i,e⟩ := List.mem_map.mp m
  exact inside p tag (List.mem_map.mpr ⟨q,(List.mem_filter.mp i).1,e⟩)

theorem ticketCost (C : Code α) (t : Bool) (F : List Gate) (tag : Gate → Mask) :
    (tickets C (demand t F tag)).length =
      2*((F.map tag).filter C.lit).length + C.ins := by
  have u (B : Board) : (tickets C B).length = ((Reverse.side B).filter C.lit).length := by
    rw [tickets,primary,Reverse.side,List.length_map,List.filter_map,List.length_map];rfl
  induction F with
  | nil => change (tickets C (start t)).length = 2*0+C.ins
           rw [u,(endpoints t).2.1];simp [Code.ins]
  | cons g F ih =>
    change (tickets C ((g.1,tag g)::(g.2,tag g)::demand t F tag)).length = _
    simp only [tickets,primary,List.length_map,List.map_cons,List.filter_cons] at ih ⊢
    by_cases a : C.lit (tag g) = true <;> simp [a] <;> omega

theorem supplyCost (C : Code α) (t : Bool) (fr : Fresh F) (tag : Gate → Mask) :
    ((wires F).filter (C.lit ∘ vector (supply t F tag))).length =
      ((F.map tag).filter C.lit).length + C.outs (!t) := by
  have q := pairedPort (A:=supply t F tag) (by rw [inputsOf];exact wiresND fr)
  rw [inputsOf,tagsOf] at q
  have l := congrArg (fun R => (List.filter C.lit R).length) q
  dsimp only at l
  rw [List.filter_map,List.length_map,List.filter_append,List.length_append] at l
  exact l
#print axioms MC.Ports.single
end MC.Ports
