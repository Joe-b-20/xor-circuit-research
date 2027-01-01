import SpillRank
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
variable {M : Mask} {I : Word} {a b c : Gate}

def edges : List Gate → List (Gate × Gate)
  | [] => []
  | g :: G => G.map (fun h => (g,h)) ++ edges G

theorem edgeLength (G : List Gate) :
    2 * (edges G).length + G.length = G.length * G.length := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [edges,List.length_append,List.length_map,List.length_cons,Nat.mul_add,
      Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul]
    omega

theorem memberEdge (u : a ∈ G) (v : b ∈ G) (n : a ≠ b) :
    (a,b) ∈ edges G ∨ (b,a) ∈ edges G := by
  induction G with
  | nil => contradiction
  | cons g G ih =>
    rw [edges]
    rcases List.mem_cons.mp u with rfl|s
    · left;exact List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨b,(List.mem_cons.mp v).resolve_left (Ne.symm n),rfl⟩))
    rcases List.mem_cons.mp v with rfl|v
    · right;exact List.mem_append.mpr (.inl (List.mem_map.mpr ⟨a,s,rfl⟩))
    exact (ih s v).imp (fun k => List.mem_append.mpr (.inr k)) (fun k => List.mem_append.mpr (.inr k))

def uses (g : Gate) (e : Gate × Gate) :=
  decide (e.1 ≠ e.2 ∧ val e.1 ∈ eqn g ∧ val e.2 ∈ eqn g)

theorem coverEq (u : x ∈ eqn g) (v : y ∈ eqn g) (n : x ≠ y) :
    ∀ z ∈ eqn g, z = x ∨ z = y ∨ z = x ^^^ y := by
  intro z m
  simp only [eqn,val,List.mem_cons,List.not_mem_nil,or_false] at u v m
  bv_decide

theorem pairUnique (p : Valid F) (m : g ∈ F) (t : h ∈ F) (s : a ∈ F) (u : b ∈ F)
    (j : uses g (a,b)) (k : uses h (a,b)) : g = h := by
  obtain ⟨d,y,z⟩ := of_decide_eq_true j
  obtain ⟨_,v,w⟩ := of_decide_eq_true k
  have r : val a ≠ val b := fun e => d (sameGate p.fr u s e)
  have edge {x y : Mask} {h : Gate} (i : x ∈ eqn h) (j : y ∈ eqn h) (n : x ≠ y) :
      x ^^^ y ∈ eqn h := by
    simp only [eqn,val,List.mem_cons,List.not_mem_nil,or_false] at i j ⊢
    bv_decide
  have a1 : val g ∈ eqn h := by
    rcases coverEq y z r _ (by simp [eqn] : val g ∈ eqn g) with e|e|e <;> rw [e]
    · exact v
    · exact w
    exact edge v w r
  have b1 : val h ∈ eqn g := by
    rcases coverEq v w r _ (by simp [eqn] : val h ∈ eqn h) with e|e|e <;> rw [e]
    · exact y
    · exact z
    exact edge y z r
  simp only [eqn,List.mem_cons,List.not_mem_nil,or_false] at a1 b1
  by_cases l : val g = val h
  · exact sameGate p.fr t m l
  have j : Child g h := a1.imp_right (fun k => k.resolve_right l)
  have k : Child h g := b1.imp_right (fun k => k.resolve_right (Ne.symm l))
  exact False.elim (noCycle p m t j k)

theorem incident (u : a ∈ G) (v : b ∈ G) (n : a ≠ b)
    (x : val a ∈ eqn g) (y : val b ∈ eqn g) :
    ∃ e ∈ (edges G).filter (uses g), e = (a,b) ∨ e = (b,a) := by
  rcases memberEdge u v n with h|h
  · exact ⟨_,List.mem_filter.mpr ⟨h,decide_eq_true ⟨n,x,y⟩⟩,.inl rfl⟩
  exact ⟨_,List.mem_filter.mpr ⟨h,decide_eq_true ⟨Ne.symm n,y,x⟩⟩,.inr rfl⟩

theorem edgeIn {e : Gate × Gate} (u : e ∈ edges G) : e.1 ∈ G ∧ e.2 ∈ G := by
  induction G with
  | nil => contradiction
  | cons g G ih =>
    rw [edges] at u
    rcases List.mem_append.mp u with w|w
    · obtain ⟨i,m,rfl⟩ := List.mem_map.mp w
      exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ m⟩
    exact ⟨List.mem_cons_of_mem _ (ih w).1,List.mem_cons_of_mem _ (ih w).2⟩

theorem prices (p : Valid F) (sub : G ⊆ F) (nd : L.Nodup) (s : L ⊆ F) :
    (L.map fun g => ((edges G).filter (uses g)).length).sum ≤ (edges G).length := by
  have localCount (E : List (Gate × Gate)) (q : E ⊆ edges G) :
      (L.map fun g => (E.filter (uses g)).length).sum ≤ E.length := by
    induction E with
    | nil =>
      have a (T : List Gate) : (T.map fun _ => (0:Nat)).sum = 0 := by
        induction T <;> simp_all
      simp [a]
    | cons e E ih =>
      obtain ⟨m,t⟩ := List.cons_subset.mp q
      obtain ⟨a,b⟩ := edgeIn m
      have single : (L.filter fun g => uses g e).length ≤ 1 := by
        by_cases l : 0 < (L.filter fun g => uses g e).length
        · obtain ⟨g,z⟩ := List.exists_mem_of_length_pos l
          obtain ⟨u,d⟩ := List.mem_filter.mp z
          apply subLen (ys:=[g]) (nd.filter _)
          intro h w
          obtain ⟨v,f⟩ := List.mem_filter.mp w
          exact List.mem_singleton.mpr (pairUnique p (s v) (s u) (sub a) (sub b) f d)
        omega
      have add (T : List Gate) :
          (T.map fun g => ((e::E).filter (uses g)).length).sum =
          (T.filter fun g => uses g e).length + (T.map fun g => (E.filter (uses g)).length).sum := by
        induction T with
        | nil => rfl
        | cons g T k =>
          rw [List.map_cons,List.sum_cons,k,List.map_cons,List.sum_cons,List.filter_cons,List.filter_cons]
          cases v : uses g e <;> simp <;> omega
      rw [add,List.length_cons];have := ih t;omega
  exact localCount _ (List.Subset.refl _)

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
