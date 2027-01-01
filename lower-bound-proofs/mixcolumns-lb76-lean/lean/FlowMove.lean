import FlowStep
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region}

def push (F : List Gate) (t : Nat) (h k : Gate) (i : Nat) (x : Mask) :=
  if x ∈ stage F then x else
  if awayAt i t ∧ x = val h then 0 else changeAt t k i x

theorem firstZero (n : val h ∉ stage F) (a : awayAt i t) : push F t h k i (val h) = 0 := by
  simp [push,n,a]

theorem secondZero (n : val k ∉ stage F) (a : awayAt i t) (v : (val k).getLsbD t) :
    push F t h k i (val k) = 0 := by
  simp [push,n,a,changeAt,v]

theorem pushAgree (p : Valid F) (q : Sole F D t h) (d : UniqueUse F D t h k)
    (oi : D (block i)) (n1 : val k ∉ stage F) (s : i ∈ positions) (u : dropHigh i)
    (m : x ∈ box (stage F) i F) (b : usedAt F i x) (n : x ∉ stage F) :
    push F t h k i x = push F t h k (i-1) x ∧ push F t h k i x &&& stripe i = 0 := by
  have z := boxOut u m n
  rw [push,push,if_neg n,if_neg n]
  by_cases y : awayAt i t ∧ x.getLsbD t
  · have a := prevAway u y.1
    by_cases l : x = val h
    · simp [y.1,l,a]
    obtain ⟨g,v,e,_⟩ := ((boxInfo _ _ _).2.2 _ m).resolve_left n
    have w : x ∈ wires F := e ▸ tailVal (List.mem_map_of_mem v)
    have f := sealBox p.fr (stageInfo p.fr).2.2.2.1 i
    have c := boxOut u ((through p q d oi f s y.1 w b n y.2 m).resolve_left l) n1
    rw [if_neg (fun r => l r.2),if_neg (fun r => l r.2),changeAt,changeAt,if_pos y,
      if_pos ⟨a,y.2⟩]
    exact ⟨rfl,by bv_decide⟩
  have v : ¬(awayAt (i-1) t ∧ x.getLsbD t) := by
    intro a
    have r : i=1 ∨ i=4 := by simpa [dropHigh] using u
    have win : Lens.window i = Lens.window (i-1) ||| stripe i := by rcases r with rfl|rfl <;> decide
    have w := congrArg (fun y : Mask => y.getLsbD t) z
    have j : (stripe i).getLsbD t = false := by simpa [a.2] using w
    exact y ⟨by rw [awayAt,win,BitVec.getLsbD_or,a.1,j];rfl,a.2⟩
  rw [if_neg (fun r : awayAt i t ∧ x = val h => y ⟨r.1,r.2.symm ▸ q.active⟩),
    if_neg (fun r : awayAt (i-1) t ∧ x = val h => v ⟨r.1,r.2.symm ▸ q.active⟩),changeAt,changeAt,if_neg y,if_neg v]
  exact ⟨rfl,z⟩

theorem pushLegal (p : Valid F) (q : Sole F D t h) (d : UniqueUse F D t h k)
    (n1 : val h ∉ stage F) (n2 : val k ∉ stage F) (v : (val k).getLsbD t) :
    Legal F D (push F t h k) := by
  refine ⟨?_,?_,fun _ s oi a _ m b n => pushAgree p q d oi n2 s a m b n,?_⟩
  · intro i s _ x m;rw [push,if_pos m];exact List.mem_cons_of_mem _ m
  · intro i s _ x m
    have w : ¬(awayAt i t ∧ x = val h) := by
      rintro ⟨a,rfl⟩
      exact Bool.eq_false_iff.mp (offTarget s a m) q.active
    simp [push,w,changeOut s m]
  intro g m i u oi nz _ _
  by_cases a : awayAt i t
  · have e : g ≠ h := by intro z;subst g;exact nz (firstZero n1 a)
    have w : g ≠ k := by intro z;subst g;exact nz (secondZero n2 a v)
    have aux (x : Mask) (r : x = g.1 ∨ x = g.2) :
        push F t h k i x = changeAt t k i x := by
      by_cases b : x ∈ stage F
      · have j : ¬x.getLsbD t := by
          intro bit;apply e;apply q.only i g oi
          refine ⟨m,u,a,?_⟩
          rcases r with r|r
          · exact .inl (r ▸ (show x ∈ stage F ∧ x.getLsbD t from ⟨b,bit⟩))
          exact .inr (r ▸ (show x ∈ stage F ∧ x.getLsbD t from ⟨b,bit⟩))
        simp [push,b,changeAt,j]
      have z : x ≠ val h := by intro z;subst x;exact w (d i g oi m u a r)
      simp [push,b,z]
    have ne : val g ≠ val h := by intro y;exact nz (by rw [y];exact firstZero n1 a)
    rw [aux _ (.inl rfl),aux _ (.inr rfl),push,if_neg (nonstage u),if_neg (fun b => ne b.2)]
    exact (changeXor t k i g).symm
  simp [push,a,changeAt,val]

end
end MC.Cut.Strip.Flow
