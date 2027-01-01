import ForceAccount
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
def whole : Nat → Bool := fun _ => true
def toll (F : List Gate) (d : Rate) (k r : Nat) := d r + if r ∈ affected F then k else 0
def countBad (F : List Gate) (B : Nat → Bool) := ((affected F).filter B).length
def sizeOfSet (B : Nat → Bool) := (blocks.filter B).length

theorem forceAll (p : Least F) :
    forced F whole = Routes.repeats F := by
  rw [forced,load,regional,show blocks.filter whole = blocks by decide,Trail.account]
  have e : outside F (fun r => !whole r) = F := by
    apply List.filter_eq_self.mpr
    intro g m
    rcases noWaste p m with a|⟨r,_,t⟩
    · exact decide_eq_true (.inl a)
    obtain ⟨_,i,s,_,y⟩ := of_decide_eq_true t
    exact decide_eq_true (.inr ⟨i,s,rfl,y⟩)
  rw [e]
  have z := Routes.balance F
  rw [allUsed p,routedCost] at z
  omega

theorem forceClean (p : Valid F) (z : countBad F B = 0) : forced F B = 0 := by
  rw [forcedFormula p B]
  apply zeros
  intro n h
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp h
  apply Nat.sub_eq_zero_of_le
  apply Nat.le_trans _ (Lens.atMostOne p m)
  apply subLen (show (((usesAt F g).filter fun i => B (block i))).Nodup from
    ((show positions.Nodup by decide).filter _).filter _)
  intro i u
  obtain ⟨s,b⟩ := List.mem_filter.mp u
  refine List.mem_filter.mpr ⟨s,decide_eq_true (fun y => ?_)⟩
  have q : block i ∈ (affected F).filter B := List.mem_filter.mpr
    ⟨List.mem_filter.mpr ⟨blockMem (List.mem_filter.mp s).1,decide_eq_true y⟩,b⟩
  have := List.length_pos_of_mem q
  unfold countBad at z;omega

theorem tollSum (F : List Gate) (B : Nat → Bool) (d : Rate) (k : Nat) :
    regional B (toll F d k) = regional B d + k * countBad F B := by
  have eq : (affected F).filter B = (blocks.filter B).filter fun i => decide (i ∈ affected F) := by
    rw [affected,List.filter_filter,List.filter_filter]
    apply List.filter_congr;intro i m
    by_cases h : crosses F i <;> simp [m,h]
  rw [countBad,eq]
  unfold regional toll
  generalize blocks.filter B = L
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,ih,List.filter_cons]
    by_cases m : i ∈ affected F <;> simp [m,Nat.mul_succ] <;> omega

/-- A minimum-cardinality family that reaches the specified density.
    Comparison is with every smaller family, including non-nested ones. -/
structure Dense (F : List Gate) (d : Rate) (k : Nat) (B : Nat → Bool) : Prop where
  present : 0 < countBad F B
  enough : regional B (toll F d k) ≤ forced F B
  tight : ∀ C, sizeOfSet C < sizeOfSet B → 0 < countBad F C →
    forced F C < regional C (toll F d k)

theorem locate (p : Least F) (l : F.length ≤ 87) {d : Rate} {T : Nat}
    (a : routedCost F = T + (blocks.map d).sum)
    (k : Nat) (n : F.length + k * (affected F).length ≤ T) :
    ∃ B, Dense F d k B := by
  have h := Routes.balance F
  rw [allUsed p] at h
  have c : 0 < (affected F).length := Lens.anyBad p.valid (by
    have q := Trail.pressure p.valid;omega)
  have pos : countBad F whole = (affected F).length := by
    unfold countBad whole;rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  have pay : regional whole d = (blocks.map d).sum := by
    unfold regional whole;rw [List.filter_eq_self.mpr (fun _ _ => rfl)]
  let ok := fun C => 0 < countBad F C ∧ regional C (toll F d k) ≤ forced F C
  obtain ⟨B,b,m⟩ := smallest ok sizeOfSet whole (by
    unfold ok;rw [forceAll p,tollSum,pos,pay];omega)
  exact ⟨B,b.1,b.2,fun C v u => Nat.lt_of_not_ge fun w => (Nat.not_le_of_lt v) (m C ⟨u,w⟩)⟩

def side (B C : Nat → Bool) (i : Nat) := B i && C i
def across (F : List Gate) (B C : Nat → Bool) (g : Gate) :=
  ((usesAt F g).any fun i => side B C (block i)) &&
  ((usesAt F g).any fun i => side B (complement C) (block i))

theorem splitList (A : List Nat) (B C : Nat → Bool) (d : Rate) :
    ((A.filter (side B C)).map d).sum + ((A.filter (side B (complement C))).map d).sum =
      ((A.filter B).map d).sum ∧
    (A.filter (side B C)).length + (A.filter (side B (complement C))).length =
      (A.filter B).length := by
  induction A with
  | nil => simp
  | cons i A ih =>
    simp only [List.filter_cons]
    cases a : B i <;> cases b : C i <;> simp [side,complement,a,b] <;> omega

theorem crossCount (p : Valid F) (B C : Nat → Bool) :
    forced F B = forced F (side B C) + forced F (side B (complement C)) +
      (F.filter (across F B C)).length := by
  rw [forcedFormula p,forcedFormula p,forcedFormula p]
  let w := fun (D : Nat → Bool) (g : Gate) =>
    ((usesAt F g).filter fun i => D (block i)).length - 1
  suffices ∀ G : List Gate, (G.map (w B)).sum =
      (G.map (w (side B C))).sum + (G.map (w (side B (complement C)))).sum +
        (G.filter (across F B C)).length from this F
  intro G
  induction G with
  | nil => rfl
  | cons g G ih =>
    have tot := (splitList (usesAt F g) (fun i => B (block i)) (fun i => C (block i)) (fun _ => 0)).2
    have eq : across F B C g ↔
        0 < ((usesAt F g).filter fun i => side B C (block i)).length ∧
        0 < ((usesAt F g).filter fun i => side B (complement C) (block i)).length := by
      have one (P : Nat → Bool) : (usesAt F g).any P ↔ 0 < ((usesAt F g).filter P).length := by
        rw [List.any_eq_true]
        constructor
        · rintro ⟨i,m,z⟩;exact List.length_pos_of_mem (List.mem_filter.mpr ⟨m,z⟩)
        intro h;obtain ⟨i,w⟩ := List.exists_mem_of_length_pos h;exact ⟨i,List.mem_filter.mp w⟩
      exact Bool.and_eq_true_iff.trans (and_congr (one _) (one _))
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,List.sum_cons,ih,List.filter_cons]
    simp only [eq]
    have ar (x y z a b c : Nat) (h : x+y=z) :
       z - 1 + (a + b + c) = x - 1 + a + (y - 1 + b) + if 0<x ∧ 0<y then c+1 else c := by
      split <;> omega
    rw [apply_ite List.length,List.length_cons]
    exact ar _ _ _ _ _ _ tot

end
end MC.Cut.Strip.Fold.Triad.Core
