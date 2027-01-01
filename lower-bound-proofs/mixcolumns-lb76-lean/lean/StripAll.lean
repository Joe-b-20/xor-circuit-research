import StripBalance
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2700000
set_option maxRecDepth 7500
variable {F G : List Gate} {tag : Gate → Mask} {K : List (Gate × Nat)}

def dirty (F : List Gate) (tag : Gate → Mask) :=
  positions.filter (fun i => decide (0 < lossAt false F tag i))
def repeated (F : List Gate) (tag : Gate → Mask) :=
  F.filter (fun g => decide (2 ≤ (sites F tag g).length))

theorem dirtyCount (F : List Gate) (tag : Gate → Mask) :
    (dirty F tag).length ≤ lostCount false F tag := by
  unfold dirty lostCount
  generalize positions = L
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.map_cons,List.sum_cons,List.filter_cons]
    split
    next u => have := of_decide_eq_true u;rw [List.length_cons];omega
    omega

theorem capacity (a : Paths F tag K) :
    K.length ≤ (repeated F tag).length * (dirty F tag).length := by
  let S := dirty F tag
  let pairs (L : List Gate) := L.flatMap fun g => S.map (Prod.mk g)
  have len (L : List Gate) : (pairs L).length = L.length * S.length := by
    induction L with
    | nil => simp [pairs]
    | cons g L ih =>
      change (S.map (Prod.mk g) ++ pairs L).length = _
      rw [List.length_append,List.length_map,ih,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm]
  rw [← len]
  apply subLen a.1
  rintro ⟨g,j⟩ m
  obtain ⟨u,v,w,x,_,_,y,e,_⟩ := a.2 _ m
  have l : 0 < lossAt false F tag j :=
    List.length_pos_of_mem (show y ∈ missing (project j) false F tag from e)
  exact List.mem_flatMap.mpr ⟨g,List.mem_filter.mpr ⟨u,decide_eq_true w⟩,
    List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨(List.mem_filter.mp v).1,decide_eq_true l⟩,rfl⟩⟩

theorem clean (h : Computes F) (r : Fresh F)
    (rec : Record F (originKey false) (F.map tag)) (n : lostCount false F tag = 0) :
    duplicates F tag = 0 ∧ F.length = 83 + overhead F tag := by
  obtain ⟨K,a,l,b⟩ := traceExact (tag:=tag) ⟨asRun h,r,rec⟩ rfl
  have u := capacity a
  have v : (dirty F tag).length = 0 := by have := dirtyCount F tag;omega
  rw [v,Nat.mul_zero] at u
  omega

theorem freshProgram (h : Computes F) (fr : Fresh F) :
    ∃ tag K, Record F (originKey false) (F.map tag) ∧ Reads false F tag ∧
      Paths F tag K ∧ K.length = duplicates F tag ∧
      F.length + K.length = 83 + overhead F tag ∧
      K.length ≤ (repeated F tag).length * (dirty F tag).length := by
  obtain ⟨U,p⟩ := buildForward h fr
  obtain ⟨tag,e,b⟩ := realize p.ok p.fr p.recd
  obtain ⟨K,a,l,c⟩ := traceExact p e
  exact ⟨tag,K,e ▸ p.recd,b,a,l,c,capacity a⟩

/-- Starts with any unrestricted implementation. Only repeated values
are removed. The retained program is an order-preserving sublist. -/
theorem unrestricted (h : Computes G) :
    ∃ F tag K, F.Sublist G ∧ wires G ⊆ wires F ∧ Computes F ∧ Fresh F ∧
      Record F (originKey false) (F.map tag) ∧ Reads false F tag ∧
      Paths F tag K ∧ K.length = duplicates F tag ∧
      F.length + K.length = 83 + overhead F tag ∧
      K.length ≤ (repeated F tag).length * (dirty F tag).length ∧
      (G.length ≤ 82 → 0 < lostCount false F tag) ∧
      (G.length ≤ 76 → 7 + overhead F tag ≤ K.length) := by
  obtain ⟨F,s,w,r,l⟩ := reduce h.1
  have q : Computes F := ⟨w,fun x o => l (h.2 x o)⟩
  obtain ⟨f,K,a,b,c,d,e,t⟩ := freshProgram q r
  have size := s.length_le
  refine ⟨F,f,K,s,l,q,r,a,b,c,d,e,t,?_,fun _ => by omega⟩
  intro u
  apply Classical.byContradiction;intro no
  have z := (clean q r a (by omega)).2
  omega

/-- The right-hand side remains to be proved. -/
theorem criterion :
    MC.Optimal88 ↔ ∀ F tag, Computes F → Fresh F → Record F (originKey false) (F.map tag) →
      5 + duplicates F tag ≤ overhead F tag := by
  constructor
  · intro opt F tag h r rec
    have a := opt.2 F h
    have b := exactCost (tag:=tag) ⟨asRun h,r,rec⟩ rfl
    omega
  intro b
  refine ⟨⟨witness,correct88,size88⟩,?_⟩
  intro G h
  obtain ⟨F,f,K,s,_,q,r,a,_,_,d,e,_⟩ := unrestricted h
  have v := b F f q r a
  have l := s.length_le
  omega
#print axioms MC.Cut.Strip.clean
#print axioms MC.Cut.Strip.unrestricted
#print axioms MC.Cut.Strip.criterion
end MC.Cut.Strip
