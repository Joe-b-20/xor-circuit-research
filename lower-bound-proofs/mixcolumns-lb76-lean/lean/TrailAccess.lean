import TrailBorrow
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

theorem Good.atPoint (q : Good F c) (m : x ∈ box (stage F) c.i F ∨ x ∈ wires (front F c c.i))
    (n : x ∉ stage F) (u : usedAt F c.i x) (v : Demand F c c.i x) :
    image c c.i x ∈ init F c c.i := by
  have r : seeAt c.i x ∈ stock0 F c := by
    rcases m with l|l
    · exact List.mem_append_right _ (Lens.support q.ok q.pos _ l u)
    exact (Lens.run q.ok q.pos (Lens.support q.ok q.pos) (q.dom _).2.1 (q.wf _)).2 _ l u
  by_cases y : (rest c.i x).getLsbD c.t
  case neg =>
    rw [atCut];apply List.mem_append_right
    simpa [image,Flow.shift,y] using r
  have t1 : ∃ h ∈ front F c (place F x c.i), val h = x ∧ place F x c.i ∈ usesAt F h := by
    rcases m with l|l
    · have d : dropHigh c.i := by
        apply Classical.byContradiction;intro z
        have b := (boxInfo (stage F) c.i F).2.1
        rw [if_neg z] at b
        exact n (b ▸ l)
      obtain ⟨g,f,e,_⟩ := ((boxInfo (stage F) c.i F).2.2 x l).resolve_left n
      have w : x ∈ wires F := e ▸ tailVal (List.mem_map_of_mem f)
      have a : c.i=1 ∨ c.i=4 := by simpa [dropHigh] using d
      have lt : place F x c.i < c.i := by rw [place,if_pos ⟨d,l⟩];omega
      rw [front,if_pos lt]
      exact source q.ok q.pos u w n
    obtain ⟨g,f,e,k⟩ := source q.ok q.pos u l n
    by_cases a : place F x c.i = c.i
    · exact ⟨g,by rw [a];exact f,e,k⟩
    have lt : place F x c.i < c.i := by have := placeLe F x c.i;omega
    exact ⟨g,by rw [front,if_pos lt];exact (q.dom _).2.1 f,e,k⟩
  obtain ⟨h,z,rfl,hc⟩ := t1
  obtain ⟨b,l,o,w,j,f⟩ := v y
  obtain ⟨d,k⟩ := restBit.mp y
  have e : Early F c (place F (val h) c.i,h) := ⟨z,blockPlace _ _ _,(q.dom _).2.1 z,hc,moved d,k⟩
  exact crossImage (q.crossing e l ⟨(q.dom _).1 l,o,w,j,f⟩) rfl r y

def Access (F : List Gate) (c : Point) (j : Nat) :=
  ∀ x, (x ∈ box (stage F) j F ∨ x ∈ wires (front F c j)) →
    usedAt F j x → Demand F c j x → image c j x ∈ init F c j

theorem Good.access (q : Good F c) (s : j ∈ positions) (l : c.i ≤ j)
    (w : dropHigh j → c.i < j → ReadyAt F c (j-1)) : Access F c j := by
  intro x m u v
  by_cases n : x ∈ stage F
  · exact q.seed s l n
  by_cases z : c.i = j
  · subst j;exact q.atPoint m n u v
  rcases m with m|m
  · have d : dropHigh j := by
      apply Classical.byContradiction;intro y
      have b := (boxInfo (stage F) j F).2.1
      rw [if_neg y] at b
      exact n (b ▸ m)
    exact borrowLater d (by omega) m n u v (w d (by omega))
  have f : front F c j = [] := by simp [front,show ¬j<c.i by omega,show j≠c.i by omega]
  rw [f] at m
  exact (n ((stageInfo q.ok.fr).1 m)).elim

end
end MC.Cut.Strip.Trail
