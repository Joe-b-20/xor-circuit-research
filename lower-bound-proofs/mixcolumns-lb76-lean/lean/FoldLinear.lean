import FoldDouble
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}
variable {w : Nat} {X Y : Mask}
open Classical

def freeMap (F : List Gate) (ρ : Mask → Mask) (g : Gate) :=
  decide (val g ∉ stage F ∧ (ρ g.1 = 0 ∨ ρ g.2 = 0 ∨ ρ (val g) = 0))

theorem linearStep (p : Valid F) (a : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (e : ∀ x ∈ wires F, x ∉ stage F → Fits F x (ρ x))
    (b : Build F P) (m : g ∈ F) (n : val g ∉ stage F)
    (u : Have F P g.1 (ρ g.1)) (v : Have F P g.2 (ρ g.2)) :
    ∃ Q, Build F Q ∧ Extends P Q ∧ Have F Q (val g) (ρ (val g)) ∧
      Bundle.totalCost Q + (if freeMap F ρ g then 1 else 0) ≤ Bundle.totalCost P + 1 := by
  have l := u.sub (T:=val g) (fun _ s z => (p.closed _ m _ s z).1)
  have h := v.sub (T:=val g) (fun _ s z => (p.closed _ m _ s z).2)
  have eq : ρ (val g) = ρ g.1 ^^^ ρ g.2 := a _ _
  by_cases o : freeMap F ρ g
  · refine ⟨P,b,stays _,?_,by simp [o]⟩
    rcases (of_decide_eq_true o).2 with y|y|y
    · simpa [eq,y] using h
    · simpa [eq,y] using l
    rw [y];exact .base List.mem_cons_self
  have j := e _ (tailVal (List.mem_map_of_mem m)) n
  rw [eq] at j ⊢
  obtain ⟨Q,d,z,k,r⟩ := b.step l h j
  exact ⟨Q,d,z,k,by rw [if_neg o,Nat.add_zero];exact r⟩

theorem linearRun (p : Valid F) (a : ∀ x y, ρ (x ^^^ y) = ρ x ^^^ ρ y)
    (e : ∀ x ∈ wires F, x ∉ stage F → Fits F x (ρ x))
    (b : Build F P) (l : Images F P ρ) (w : wellFormed G) (sub : G ⊆ F) :
    ∃ Q, Build F Q ∧ Images F Q ρ ∧ (∀ x ∈ wires G, Have F Q x (ρ x)) ∧
    Bundle.totalCost Q + (G.filter (freeMap F ρ)).length +
      (G.filter (fun g => (stage F).contains (val g))).length ≤ Bundle.totalCost P + G.length := by
  induction G with
  | nil =>
    exact ⟨P,b,l,fun _ m => .base (l _ ((stageInfo p.fr).1 m)),by simp⟩
  | cons g G ih =>
    obtain ⟨⟨u,v⟩,o⟩ := wf_cons.mp w
    obtain ⟨m,sb⟩ := List.cons_subset.mp sub
    obtain ⟨R,c,L,h,d⟩ := ih o sb
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    by_cases n : val g ∈ stage F
    · have y : ¬freeMap F ρ g := by simp [freeMap,n]
      have k : ρ (val g) ∈ top R := L _ n
      refine ⟨R,c,L,?_,?_⟩
      · intro x z;rcases List.mem_cons.mp z with rfl|z
        · exact .base k
        exact h _ z
      rw [if_neg y,if_pos (List.contains_iff_mem.mpr n),List.length_cons];omega
    obtain ⟨Q,c1,z,k,r⟩ := linearStep p a e c m n (h _ u) (h _ v)
    refine ⟨Q,c1,fun _ w => z.base (L _ w),?_,?_⟩
    · intro x j;rcases List.mem_cons.mp j with rfl|j
      · exact k
      exact (h _ j).more z
    rw [if_neg (fun y => n (List.contains_iff_mem.mp y))]
    split <;> rename_i y <;> simp only [y,↓reduceIte,List.length_cons] at r ⊢ <;> omega

end
end MC.Cut.Strip.Fold
