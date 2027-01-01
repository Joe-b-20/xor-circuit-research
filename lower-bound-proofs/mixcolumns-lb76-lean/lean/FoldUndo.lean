import FoldLinear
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

theorem undo (L : Word) (a : ∀ x ∈ L, ρ x ∈ I) (m : T ∈ I)
    (v : ∀ x ∈ L, ρ x = if dot f (nib t x) then τ x ^^^ T else τ x) :
    ∃ K : List Gate, containsAll I K ∧ K.length = (L.filter (fun x => dot f (nib t x))).length ∧
      ∀ x ∈ L, τ x ∈ K.map val ++ I := by
  induction L with
  | nil => exact ⟨[],True.intro,rfl,by simp⟩
  | cons x L ih =>
    obtain ⟨K,h,y,z⟩ := ih (fun _ w => a _ (List.mem_cons_of_mem _ w))
      (fun _ w => v _ (List.mem_cons_of_mem _ w))
    have e := v x List.mem_cons_self;have d := a x List.mem_cons_self
    rw [List.filter_cons];split
    next g =>
      rw [if_pos g] at e
      refine ⟨(ρ x,T)::K,⟨List.mem_append_right _ d,List.mem_append_right _ m,h⟩,
        by simp [y],?_⟩
      intro u j;rcases List.mem_cons.mp j with rfl|j
      · rw [List.map_cons,show val (ρ u,T) = τ u from by simp only [val,e];bv_decide]
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (z _ j)
    next g =>
      rw [if_neg g] at e
      refine ⟨K,h,y,?_⟩
      intro u j;rcases List.mem_cons.mp j with rfl|j
      · rw [←e];exact List.mem_append_right _ d
      exact z _ j

theorem patchDouble (p : Valid F) (x : X ∈ stage F) (y : Y ∈ stage F)
    (d : i ∈ positions) (t w : Nat) (f u : Nib) :
    Patch F (double t w X Y f u) i (repairAt 8 t f i + repairAt 8 w u i) := by
  let I := stockFor F (double t w X Y f u) i
  have h : X ∈ I := onShelf _ _ _ (.inr x)
  have k : Y ∈ I := onShelf _ _ _ (.inr y)
  obtain ⟨A,l,a,c⟩ := undo (τ:=project w Y u) (f:=f) (t:=t) (primary (col i))
    (fun _ => haveOutput p (double t w X Y f u) d) h (by
      intro x _;unfold double;unfold project;split <;> bv_decide)
  obtain ⟨B,z,b,m⟩ := undo (τ:=id) (f:=u) (t:=w) (primary (col i))
    c (List.mem_append_right _ k) (fun _ _ => rfl)
  refine ⟨B ++ A,appendRuns l z,?_,?_⟩
  · simp [List.length_append,a,b,repairAt,Nat.add_comm]
  intro x j;rw [List.map_append,List.append_assoc];exact m _ j

theorem sumDouble (a : t ∈ positions) (b : w ∈ positions) (f u : Nib) :
    (positions.map (fun i => repairAt 8 t f i + repairAt 8 w u i)).sum =
      globalCost (t == 7) f + globalCost (w == 7) u := by
  rw [←globalCount _ a,←globalCount _ b]
  generalize positions = L
  induction L with
  | nil => rfl
  | cons x L ih => simp only [List.map_cons,List.sum_cons,ih];omega

theorem planDouble (p : Valid F) (a : t ∈ positions) (b : w ∈ positions)
    (m : localTo t X) (n : localTo w Y) (x : X ∈ stage F) (y : Y ∈ stage F)
    (tw : t ≠ w) (f u : Nib) :
    ∃ Q, Build F Q ∧ Images F Q (double t w X Y f u) ∧
      Bundle.totalCost Q ≤ kept F + (extra (book F t) (nib t X) f).length +
        (extra (book F w) (nib w Y) u).length := by
  obtain ⟨P,c,z,h⟩ := supply p a x m f
  obtain ⟨Q,d,l,k,g⟩ := moreSupply c p b y n u
  refine ⟨Q,d,?_,by omega⟩
  intro v r
  by_cases e : nib t v = 0
  · have q : project t X f v = v := by simp [project,e,dot]
    rw [double,q,show v ^^^ project w Y u v ^^^ v = project w Y u v by bv_decide];exact k _ r
  have q : project w Y u v = v := by
    have v1 := otherNib a b tw ((stageInfo p.fr).2.2.1 _ r t a e)
    simp [project,v1,dot]
  rw [double,q,show project t X f v ^^^ v ^^^ v = project t X f v by bv_decide];exact l (z _ r)

end
end MC.Cut.Strip.Fold
