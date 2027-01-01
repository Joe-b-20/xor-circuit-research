import TrailPlan
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

/-- Conditional demand allows a clean output to be read without an outgoing edge. -/
def Demand (F : List Gate) (c : Point) (j : Nat) (x : Mask) :=
  (rest j x).getLsbD c.t →
    ∃ b : Spot, b.2 ∈ back F c b.1 ∧ b.1 ∈ usesAt F b.2 ∧ awayAt b.1 c.t ∧
      (x = b.2.1 ∨ x = b.2.2) ∧ place F x b.1 = place F x j

def ReadyAt (F : List Gate) (c : Point) (i : Nat) :=
  ∀ x ∈ wires F, usedAt F i x → Demand F c i x → image c i x ∈ Bundle.stock (build F c) i

theorem prevPlain (d : dropHigh j) : ¬dropHigh (j-1) ∧ j-1 ∈ positions := by
  have z : j=1 ∨ j=4 := by simpa [dropHigh] using d
  rcases z with rfl|rfl <;> decide

theorem freeKey (c : Point) (d : dropHigh j) (e : j-1 = c.i) :
    key c &&& stripe j = 0 := by
  have a : j = 1 ∨ j = 4 := by simpa [dropHigh] using d
  have y : Lens.window c.i &&& stripe j = 0 := by rw [←e];rcases a with rfl|rfl <;> decide
  unfold key seeAt;bv_decide

theorem sameLater (d : dropHigh j) (l : c.i < j) (e : block j = block c.i) :
    j-1 = c.i := by
  have a : j=1 ∨ j=4 := by simpa [dropHigh] using d
  unfold block at e;rw [if_pos d] at e;split at e <;> omega

theorem receive (F : List Gate) (c : Point) (d : dropHigh j)
    (m : x ∈ Bundle.stock (build F c) (j-1)) (z : x &&& stripe j = 0) :
    x ∈ init F c j := by
  by_cases v : x = 0
  · rw [v];exact zeroInit _ _ _
  apply List.mem_append_right
  apply List.mem_cons_of_mem
  apply List.mem_append_right
  rw [Bundle.carry,if_pos d]
  rw [Bundle.stock,Bundle.plain _ (prevPlain d).1] at m
  exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp m).imp_right
    (fun u => (List.mem_cons.mp u).resolve_left v)),beq_iff_eq.mpr z⟩

theorem Good.offsetHere (q : Good F c) (l : c.i ≤ j) : offset c j ∈ init F c j := by
  have v : key c ∈ init F c c.i := by rw [atCut];exact List.mem_append_right _ q.key0
  rw [offset];split
  next e =>
    by_cases b : c.i = j
    · subst j;exact v
    have d : dropHigh j := by
      apply Classical.byContradiction;intro n
      unfold block at e;rw [if_neg n] at e;split at e <;> omega
    have a := sameLater d (by omega) e
    exact receive _ _ d (by rw [a];exact initSub _ _ _ v) (freeKey c d a)
  exact zeroInit _ _ _

theorem Good.seed (q : Good F c) (s : j ∈ positions) (l : c.i ≤ j) (m : x ∈ stage F) :
    image c j x ∈ init F c j := by
  by_cases a : seeAt j x = 0
  · rw [image,Flow.shift,a];split
    · simpa using q.offsetHere l
    simpa using zeroInit F c j
  have e := Lens.intact s ((stageInfo q.ok.fr).2.2.1 _ m) a
  simpa [image,Flow.shift,Flow.rest,e] using baseInit m c j

theorem passLater (d : dropHigh j) (l : c.i < j)
    (m : x ∈ box (stage F) j F) (n : x ∉ stage F) :
    image c j x = image c (j-1) x ∧ image c j x &&& stripe j = 0 := by
  have a : j=1 ∨ j=4 := by simpa [dropHigh] using d
  obtain ⟨e,f⟩ := sameView d (by rw [(freeAt a).2.1];exact boxOut d m n)
  have z : offset c j &&& stripe j = 0 := by
    rw [offset];split
    next v => exact freeKey c d (sameLater d l v)
    simp
  constructor
  · simp only [image,Flow.shift,Flow.rest,e,offset,blockEq d]
  rw [image,Flow.shift];split <;> bv_decide

theorem previousDemand (d : dropHigh j) (m : x ∈ box (stage F) j F)
    (n : x ∉ stage F) (v : Demand F c j x) : Demand F c (j-1) x := by
  have w : place F x j = j-1 := by rw [place,if_pos ⟨d,m⟩]
  have z : place F x (j-1) = j-1 := by simp [place,(prevPlain d).1]
  have y := placedView x n j
  rw [w] at y
  intro b
  obtain ⟨a,h,k,l,r,f⟩ := v (by simpa only [Flow.rest,y] using b)
  exact ⟨a,h,k,l,r,by rw [z,f,w]⟩

theorem borrowLater (d : dropHigh j) (l : c.i < j)
    (m : x ∈ box (stage F) j F) (n : x ∉ stage F)
    (u : usedAt F j x) (v : Demand F c j x) (z : ReadyAt F c (j-1)) :
    image c j x ∈ init F c j := by
  have a : j=1 ∨ j=4 := by simpa [dropHigh] using d
  obtain ⟨g,f,r,_⟩ := ((boxInfo (stage F) j F).2.2 x m).resolve_left n
  have w : x ∈ wires F := r ▸ tailVal (List.mem_map_of_mem f)
  have b : usedAt F (j-1) x := by
    rcases a with rfl|rfl
    · exact borrowed (i:=0) (.inl rfl) m u
    exact borrowed (i:=3) (.inr rfl) m u
  obtain ⟨e,y⟩ := passLater (c:=c) d l m n
  exact receive _ _ d (by rw [e];exact z _ w b (previousDemand d m n v)) y

end
end MC.Cut.Strip.Trail
