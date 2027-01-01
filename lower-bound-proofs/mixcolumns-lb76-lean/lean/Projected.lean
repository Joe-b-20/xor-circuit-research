import SixForms
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 4500000
set_option maxRecDepth 8000

def paint (t : Bool) (L : List Gate) (x : Mask) :=
  if x ∈ absent t L then (colors t x).headD 0 else project t (lab t x)
def projected (t : Bool) (L : List Gate) (K : Word) (g : Gate) :=
  ((eqn g).all K.contains) &&
    (sums ((absent t L).flatMap (bill t))).contains (xx ((eqn g).map (paint t L)))
def gap (t : Bool) (L : List Gate) (K : Word) (g : Gate) :=
  K.contains (val g) && !projected t L K g
def fund (t : Bool) (L : List Gate) (K : Word) (gs : List Gate) :=
  ((gs.filter (gap t L K)).map fun g => paint t L (val g)) ++ (absent t L).flatMap (bill t)

variable {t : Bool} {K : Word} {gs L : List Gate} {x : Mask}

theorem memberSum {A : Word} (m : x ∈ A) : x ∈ sums A := by
  induction A with
  | nil => contradiction
  | cons a A ih =>
    rcases List.mem_cons.mp m with rfl|u
    · exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,zero _,BitVec.xor_zero⟩))
    exact List.mem_append.mpr (.inl (ih u))

theorem oddPaint (t : Bool) (L : List Gate) (ox : oddMask x = true) :
    paint t L x = project t (lab t x) := by
  have nx : x ∉ absent t L := by
    intro m
    have := (List.mem_filter.mp (List.mem_filter.mp m).1).2
    simp [ox] at this
  simp [paint,nx]

theorem fundGrowth (t : Bool) (L : List Gate) (K : Word) (wf : wellFormed gs) :
    ∀ x ∈ wires gs, x ∈ K → paint t L x ∈ sums (fund t L K gs) := by
  induction gs with
  | nil =>
    intro x m _
    have p : x ∈ core t := List.mem_append.mpr (.inl m)
    rw [oddPaint t L (boundary_odd t x p),(facts t).1 x m,show project t 0 = 0 by cases t <;> rfl]
    exact zero _
  | cons g gs ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    have prev : sums (fund t L K gs) ⊆ sums (fund t L K (g::gs)) := by
      intro v hv
      by_cases p : gap t L K g = true
      · simpa only [fund,List.filter_cons,p,if_true,List.map_cons,List.cons_append,sums] using
          (show v ∈ sums (fund t L K gs) ++ (sums (fund t L K gs)).map (paint t L (val g) ^^^ ·)
            from List.mem_append.mpr (.inl hv))
      simpa [fund,List.filter_cons,p] using hv
    intro x m u
    rcases List.mem_cons.mp m with rfl|o
    · by_cases p : gap t L K g = true
      · simp only [fund,List.filter_cons,p,if_true,List.map_cons,List.cons_append,sums]
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,zero _,BitVec.xor_zero⟩))
      have k : projected t L K g = true := by simpa [gap,u] using p
      simp [projected,eqn,xx] at k
      obtain ⟨⟨l,r,_⟩,z⟩ := k
      have sub : sums ((absent t L).flatMap (bill t)) ⊆ sums (fund t L K gs) :=
        included fun _ i => memberSum (List.mem_append.mpr (.inr i))
      have v := add (add (ih w _ a l) (ih w _ b r)) (sub z)
      apply prev
      simpa only [← BitVec.xor_assoc,BitVec.xor_assoc (paint t L g.1 ^^^ paint t L g.2)
        (paint t L g.1) (paint t L g.2),BitVec.xor_self,BitVec.zero_xor] using v
    exact prev (ih w _ o u)

def chosen (t : Bool) := (special t).filter fun x => project t (lab t x) != 0
def needBits (t : Bool) := if t then 4 else 8
theorem independentColors (t : Bool) :
    let marks := (chosen t).map fun x => project t (lab t x)
    marks.length = needBits t ∧ (sums marks).Nodup := by
  cases t <;> native_decide

theorem fundSize (ok : Run t gs) (c : core t ⊆ K) :
    needBits t ≤ (gs.filter (gap t gs K)).length + ((absent t gs).flatMap (bill t)).length := by
  obtain ⟨w,nd⟩ := independentColors t
  have sub : sums ((chosen t).map fun x => project t (lab t x)) ⊆ sums (fund t gs K gs) := by
    apply included
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    obtain ⟨a,b⟩ := (facts t).2.1 _ (List.mem_filter.mp hu).1
    rw [← oddPaint t gs b]
    exact fundGrowth _ _ _ ok.1 _ (ok.2 a) (c a)
  have le := Sharing.length_le nd (fun _ m => sub m)
  rw [sumsize,sumsize,w,fund,List.length_append,List.length_map] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem spaceFor (ok : Run t gs) (fr : Fresh gs) (c : core t ⊆ K) :
    32 + needBits t + (gs.filter (projected t gs K)).length ≤ K.length + ((absent t gs).flatMap (bill t)).length := by
  have n : (wires gs).Nodup := by
    clear ok
    induction gs with
    | nil => exact (List.nodup_append.mp (endpoints t).2.2.2.2.2.2.1).1
    | cons g gs ih => exact List.nodup_cons.mpr ⟨fr.1,ih fr.2⟩
  have s : ((wires gs).filter K.contains).length ≤ K.length :=
    subLen (n.filter _) fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp m).2
  have p : (inputs.filter K.contains) = inputs := List.filter_eq_self.mpr fun x i =>
    List.contains_iff_mem.mpr (c (List.mem_append.mpr (.inl i)))
  have a (L : List Gate) : (L.filter (gap t gs K)).length +
      (L.filter (projected t gs K)).length = ((L.map val).filter K.contains).length := by
    induction L with
    | nil => rfl
    | cons g L ih =>
      have r : projected t gs K g = true → K.contains (val g) = true := fun i =>
        List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp i).1 _ (by simp [eqn])
      have z : gap t gs K g = (K.contains (val g) && !projected t gs K g) := rfl
      simp only [List.filter_cons,List.map_cons,z]
      cases l : K.contains (val g) <;> cases k : projected t gs K g <;>
        simp only [Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
          Bool.false_eq_true,if_true,if_false,List.length_cons] <;> try omega
      have := r k;rw [l] at this;contradiction
  rw [wires,List.filter_append,List.length_append,p,← a] at s
  have := fundSize ok c
  have : inputs.length = 32 := rfl
  omega

end MC.Reverse
