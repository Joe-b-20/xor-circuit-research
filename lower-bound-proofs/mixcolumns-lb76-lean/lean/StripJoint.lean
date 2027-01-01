import StripOne
namespace MC.Cut.Strip.Back
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Cut.Strip.Kind
set_option maxHeartbeats 3200000
set_option maxRecDepth 7800
variable {F : List Gate} {U : Word} {tag : Gate → Mask} {j p k : Nat}

def plain (F : List Gate) (tag : Gate → Mask) (j : Nat) :=
  (F.filter fun g => pay (stage F) tag j g && !saved (stage F) F tag j g).length
def gain (F : List Gate) (tag : Gate → Mask) (j : Nat) :=
  plain F tag j - volume F tag j
def positionsCost (F : List Gate) (tag : Gate → Mask) :=
  total (stage F) + (positions.map (volume F tag)).sum

theorem other (s : Forward F U) (eq : U = F.map tag) (h : j ∈ positions) :
    ∃ Q : List Gate, containsAll (0::stage F) Q ∧
    primary (col j) ⊆ Q.map val ++ (0::stage F) ∧ Q.length ≤ plain F tag j := by
  obtain ⟨a,_,_,r,_⟩ := stageInfo s.fr
  obtain ⟨Q,w,o,v⟩ := usableForward s eq a r h
  have z : portion (stage F) tag F j ≤ plain F tag j + saving (stage F) F tag j :=
    partitionEach (pay (stage F) tag j) (saved (stage F) F tag j) F
  exact ⟨Q,w,o,by omega⟩

theorem purePlus (r : Fresh F) : ∀ x ∈ (0 : Mask)::stage F, Pure x := by
  intro x m
  rcases List.mem_cons.mp m with rfl|q
  · exact fun i _ u => (u (nib0 i)).elim
  exact (stageInfo r).2.2.1 x q

theorem bookUnit (I : Word) (i : Nat) : book i (0::I) = book i I := by
  change flag (nib i 0) ||| book i I = _
  rw [show nib i 0 = 0 from nib0 i,show flag 0 = 0 by decide];simp

theorem unchangedGroup (F : List Gate) (tag : Gate → Mask) (h : ¬dropHigh j) :
    plain F tag j = volume F tag j := by
  have v := (boxInfo (stage F) j F).2.1
  rw [if_neg h] at v
  unfold volume live;rw [v];rfl

theorem payOne (s : Forward F U) (eq : U = F.map tag)
    (d : (p = 1 ∧ k = 4) ∨ (p = 4 ∧ k = 1)) :
    87 ≤ positionsCost F tag + gain F tag k := by
  let q := fun i => if i = p then volume F tag i else plain F tag i
  have c : 87 ≤ total (stage F) + (positions.map q).sum := by
    apply price87 (W:=fun i => book i (stage F)) (p:=p) (by omega)
    · have y := positionBound s eq (j:=p) (by
        rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide)
      have a : dropHigh p := by rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
      have b : freePos (prev p) := by rcases d with ⟨rfl,_⟩|⟨rfl,_⟩ <;> decide
      rw [billAt,if_pos a,feeAt,if_pos a,if_pos b,(budgets _).2.2.1,Nat.add_zero] at y
      unfold q;rw [if_pos rfl];omega
    intro i h n
    obtain ⟨Q,w,o,l⟩ := other s eq h
    have y := pack h (purePlus s.fr) w o l
    simp only [bookUnit] at y
    unfold q;rw [if_neg n];exact y
  have t : (positions.map q).sum ≤ (positions.map (volume F tag)).sum + gain F tag k := by
    have b := sumTwo positions q (volume F tag) (fun i => if i = k then gain F tag k else 0) (by
      intro i _
      unfold q;dsimp only
      split
      · omega
      next n =>
        split
        next r =>
          subst i;unfold gain;omega
        next r =>
          have off : ¬ dropHigh i := by simp [dropHigh];omega
          rw [unchangedGroup _ _ off,Nat.add_zero];exact Nat.le_refl _)
    have e : ∀ v : Nat, (positions.map fun i => if i = k then v else 0).sum = v := by
      intro v
      rcases d with ⟨_,rfl⟩|⟨_,rfl⟩ <;>
        simp [show positions = [0,1,2,3,4,5,6,7] by decide]
    rw [e] at b;exact b
  unfold positionsCost;omega

theorem payBoth (s : Forward F U) (eq : U = F.map tag) :
    90 ≤ positionsCost F tag + gain F tag 1 + gain F tag 4 := by
  have c := price90 (0::stage F) (plain F tag) (fun _ => 0) (by
    intro j h
    obtain ⟨Q,w,o,v⟩ := other s eq h
    obtain ⟨R,b⟩ := group8 h (purePlus s.fr) w o
    exact ⟨R,by dsimp only;omega⟩)
  have e : total (0::stage F) = total (stage F) := by simp only [total,bill,bookUnit]
  rw [e] at c
  have a : (positions.map (plain F tag)).sum ≤
      (positions.map (volume F tag)).sum + gain F tag 1 + gain F tag 4 := by
    rw [show positions = [0,1,2,3,4,5,6,7] by decide]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,
      unchangedGroup F tag (j:=0) (by decide),unchangedGroup F tag (j:=2) (by decide),
      unchangedGroup F tag (j:=3) (by decide),unchangedGroup F tag (j:=5) (by decide),
      unchangedGroup F tag (j:=6) (by decide),unchangedGroup F tag (j:=7) (by decide)]
    unfold gain;omega
  unfold positionsCost;omega

def reserve (F : List Gate) (tag : Gate → Mask) :=
  unusedGates F tag + ((F.filter (fun g => (stage F).contains (val g))).length - total (stage F))

theorem joint (s : Forward F U) (eq : U = F.map tag) :
    87 + reserve F tag ≤ F.length + duplicates F tag + gain F tag 1 ∧
    87 + reserve F tag ≤ F.length + duplicates F tag + gain F tag 4 ∧
    90 + reserve F tag ≤ F.length + duplicates F tag + gain F tag 1 + gain F tag 4 := by
  have a := payOne s eq (p:=4) (k:=1) (by decide)
  have b := payOne s eq (p:=1) (k:=4) (by decide)
  have c := payBoth s eq
  have d := transfer F tag
  rw [recount] at d
  have v := (stageInfo s.fr).2.2.2.2
  unfold positionsCost at a b c
  unfold reserve;omega
#print axioms MC.Cut.Strip.Back.joint
end MC.Cut.Strip.Back
