import FlowPorts
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {D : Region}

def rest (i : Nat) (x : Mask) := x ^^^ seeAt i x

theorem restBit : (rest i x).getLsbD t ↔ awayAt i t ∧ x.getLsbD t := by
  unfold rest awayAt seeAt
  rw [BitVec.getLsbD_xor,BitVec.getLsbD_and]
  cases x.getLsbD t <;> cases (Lens.window i).getLsbD t <;> decide

def rawIn (F : List Gate) (i : Nat) (x : Mask) :=
  if x ∈ stage F then rest i x else 0

def incoming (F : List Gate) (i : Nat) (g : Gate) := rawIn F i g.1 ^^^ rawIn F i g.2

theorem rawBit : (rawIn F i x).getLsbD t ↔ x ∈ stage F ∧ awayAt i t ∧ x.getLsbD t := by
  by_cases v : x ∈ stage F <;> simp [rawIn,v,restBit]

theorem portBit (p : Valid F) (m : g ∈ F) (s : i ∈ usesAt F g) :
    (incoming F i g).getLsbD t ↔ Lens.entry F t i g := by
  have n (v : (rawIn F i g.1).getLsbD t) (w : (rawIn F i g.2).getLsbD t) : False := by
    obtain ⟨l,_,a⟩ := rawBit.mp v
    obtain ⟨r,_,b⟩ := rawBit.mp w
    have y := congrArg (fun x : Mask => x.getLsbD t) (stageDisjoint p m s l r)
    simp [a,b] at y
  rw [incoming,BitVec.getLsbD_xor]
  have y : ((rawIn F i g.1).getLsbD t ^^ (rawIn F i g.2).getLsbD t) =
      ((rawIn F i g.1).getLsbD t || (rawIn F i g.2).getLsbD t) := by
    cases a : (rawIn F i g.1).getLsbD t <;> cases b : (rawIn F i g.2).getLsbD t <;>
      first | rfl | exact (n a b).elim
  rw [y,Bool.or_eq_true,rawBit,rawBit]
  simp only [Lens.entry,m,s,true_and]
  constructor
  · rintro (⟨a,b,c⟩|⟨a,b,c⟩)
    · exact ⟨b,.inl ⟨a,c⟩⟩
    exact ⟨b,.inr ⟨a,c⟩⟩
  rintro ⟨b,⟨a,c⟩|⟨a,c⟩⟩
  · exact .inl ⟨a,b,c⟩
  exact .inr ⟨a,b,c⟩

theorem sameIn (p : Valid F) (b : Tight F D) (d : Pair F D i h j k) :
    incoming F i h = incoming F j k := by
  apply BitVec.eq_of_getLsbD_eq;intro t _
  apply Bool.eq_iff_iff.mpr
  rw [portBit p d.left d.lused,portBit p d.right d.rused]
  exact ⟨fun e => (both p b d ⟨_,_,d.oi,e⟩).2,fun e => (both p b d ⟨_,_,d.oj,e⟩).1⟩

theorem splitStage (p : Valid F) (s : i ∈ positions) (m : x ∈ stage F) :
    rest i x = 0 ∨ rest i x = x := by
  by_cases n : seeAt i x = 0
  · right;simp [rest,n]
  left;simp [rest,Lens.intact s ((stageInfo p.fr).2.2.1 _ m) n]

theorem rawCases (p : Valid F) (s : i ∈ positions) (x : Mask) :
    rawIn F i x = 0 ∨ x ∈ stage F ∧ rawIn F i x = x := by
  by_cases m : x ∈ stage F
  · simpa [rawIn,m] using splitStage p s m
  exact .inl (by simp [rawIn,m])

theorem inCases (p : Valid F) (s : i ∈ positions) (g : Gate) :
    incoming F i g = 0 ∨ incoming F i g ∈ stage F ∨ incoming F i g = val g := by
  rcases rawCases p s g.1 with a|⟨l,a⟩ <;> rcases rawCases p s g.2 with b|⟨r,b⟩
  · left;simp [incoming,a,b]
  · right;left;simpa [incoming,a,b] using r
  · right;left;simpa [incoming,a,b] using l
  exact .inr (.inr (by rw [incoming,a,b];rfl))

theorem oneMask (p : Valid F) (b : Tight F D) (d : Pair F D i h j k)
    (e : Lens.entry F t i h) : incoming F i h ≠ 0 ∧ incoming F i h ∈ stage F := by
  have z : incoming F i h ≠ 0 := by
    intro z
    have v := (portBit p d.left d.lused).mpr e
    simp [z] at v
  refine ⟨z,?_⟩
  have a := inCases p (List.mem_filter.mp d.lused).1 h
  have c := inCases p (List.mem_filter.mp d.rused).1 k
  rw [←sameIn p b d] at c
  rcases a.resolve_left z with l|l
  · exact l
  rcases c.resolve_left z with r|r
  · exact r
  exact (d.diff (sameGate p.fr d.right d.left (l.symm.trans r))).elim

end
end MC.Cut.Strip.Flow
