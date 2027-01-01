import SupplyLimit
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 9000000
set_option maxRecDepth 18000
variable {G : List Gate} {I S : Word} {A B : Terms} {r : Dict}

theorem permRead (p : A.Perm B) (i : Nat) : read A i = read B i := by
  induction p with
  | nil => rfl
  | cons a _ ih =>
    change ((if a.1.getLsbD i then a.2 else 0) ^^^ _) = (_ ^^^ _)
    unfold read at ih;rw [ih]
  | swap a b l =>
    change (_ ^^^ (_ ^^^ read l i)) = (_ ^^^ (_ ^^^ read l i))
    bv_decide
  | trans _ _ u v => exact u.trans v

theorem permHit (p : A.Perm B) (h : hit A) : hit B :=
  fun i m => by rw [←permRead p];exact h i m

def adjust (z : Nib) (p : Nib × Mask) :=
    (p.1 ^^^ (if even p.1 then 0 else z),p.2)

theorem adjustRead (A : Terms) (z : Nib) (i : Nat) (m : i ∈ List.range 4) :
    read (A.map (adjust z)) i = read A i ^^^
    (if z.getLsbD i then read A 0 ^^^ read A 1 ^^^ read A 2 ^^^ read A 3 else 0) := by
  induction A with
  | nil => simp [read]
  | cons a A ih =>
    rw [List.map_cons]
    change ((if (adjust z a).1.getLsbD i then (adjust z a).2 else 0) ^^^ read (A.map (adjust z)) i) = _
    rw [ih]
    have v : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by have := List.mem_range.mp m;omega
    rcases v with rfl|rfl|rfl|rfl <;> simp only [adjust,even,read,List.foldr_cons] <;> bv_decide

theorem shiftHit (h : hit A) (z : Nib) : hit (A.map (adjust z)) := by
  have dist (x y : Mask) : (x ^^^ y) &&& imageMask = (x &&& imageMask) ^^^ (y &&& imageMask) := by bv_decide
  have sum : (read A 0 ^^^ read A 1 ^^^ read A 2 ^^^ read A 3) &&& imageMask = 0 := by
    rw [dist,dist,dist,
        h 0 (by decide),h 1 (by decide),h 2 (by decide),h 3 (by decide)]
    decide
  intro i m
  rw [adjustRead _ _ _ m, dist,h i m]
  split <;> simp [sum]

theorem doubleTag (h : ¬(A.map Prod.fst).Nodup) :
    ∃ a u v L, A.Perm ((a,u)::(a,v)::L) := by
  induction A with
  | nil => exact (h List.nodup_nil).elim
  | cons t A ih =>
    obtain ⟨a,u⟩ := t
    rw [List.map_cons,List.nodup_cons] at h
    by_cases d : a ∈ A.map Prod.fst
    · obtain ⟨⟨b,v⟩,m,e⟩ := List.mem_map.mp d
      change b = a at e
      subst b
      exact ⟨a,u,v,_,(List.perm_cons_erase m).cons _⟩
    obtain ⟨b,x,y,L,p⟩ := ih (fun t => h ⟨d,t⟩)
    exact ⟨b,x,y,(a,u)::L,(p.cons _).trans ((List.Perm.swap _ _ _).trans
      ((List.Perm.swap _ _ _).cons _))⟩

theorem mergeFive (h : hit A) (k : ∀ t ∈ A, t.2 ∈ S ∧ inside t.1 r)
    (z : (0:Mask) ∈ S) (m : Right.narrow r) (l : A.length = 5)
    (ev : ∀ t ∈ A, even t.1) : finish S 2 := by
  have nd : ¬(A.map Prod.fst).Nodup := by
    intro d
    have sub : A.map Prod.fst ⊆ 0::(Right.evenList.filter fun x => decide (inside x r)) := by
      intro x q
      obtain ⟨t,u,rfl⟩ := List.mem_map.mp q
      by_cases a : t.1 = 0
      · exact List.mem_cons.mpr (.inl a)
      have e : ∀ x : Nib, even x → x ≠ 0 → x ∈ Right.evenList := by native_decide
      exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨e _ (ev _ u) a,decide_eq_true (k _ u).2⟩)
    have n := subLen d sub
    rw [List.length_map,List.length_cons] at n;unfold Right.narrow at m;omega
  obtain ⟨a,u,v,L,p⟩ := doubleTag nd
  have t := permHit p h
  have q := p.length_eq
  simp only [List.length_cons] at q
  have y := fun x w => k x (p.symm.subset w)
  simp only [List.forall_mem_cons] at y
  have j : hit ((a,u ^^^ v)::L) := by
    intro i w
    rw [← t i w]
    simp only [read,List.foldr_cons]
    cases a.getLsbD i <;> simp <;> bv_decide
  have b : canPay ((u ^^^ v)::S) 1 := by
    refine enough j (by rw [List.length_cons];omega) (r:=r) ?_ (by intro h;omega) (fun _ _ => m)
    intro x b
    rcases List.mem_cons.mp b with rfl|b
    · exact ⟨List.mem_cons_of_mem _ z,by change inside 0 r;rw [inside,show flag 0 = 0 by decide];simp⟩
    rcases List.mem_cons.mp b with rfl|b
    · exact ⟨List.mem_cons_self,y.1.2⟩
    exact ⟨List.mem_cons_of_mem _ (y.2.2 _ b).1,(y.2.2 _ b).2⟩
  obtain ⟨H,t,w,d⟩ := spend b
  refine ⟨H ++ [(u,v)],by rw [List.length_append];simp;omega,?_,?_⟩
  · exact appendRun (G:=[(u,v)]) ⟨y.1.1,y.2.1.1,True.intro⟩ w
  rw [List.map_append,List.append_assoc];exact d
end MC.Cut.Strip.Supply
