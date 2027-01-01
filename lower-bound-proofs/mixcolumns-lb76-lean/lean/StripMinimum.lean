import StripBridge
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {F T G : List Gate} {U : Word} {tag : Gate → Mask}

def Minimum (F : List Gate) : Prop :=
  Computes F ∧ ∀ G, Computes G → F.length ≤ G.length

theorem leastBoth (m : Minimum F) : Least F.length := by
  intro t G ok
  obtain ⟨A,_,a,_,_,_,l,_⟩ := MC.Reverse.paired ok
  have u : Computes A := ⟨a.1,fun _ i => a.2 (List.mem_append.mpr (.inr i))⟩
  exact Nat.le_trans (m.2 A u) l

/-- Every minimum forward program admits a matching transpose. The original
program is unchanged. No lexicographic choice of minimum is needed here. -/
theorem matchAll (m : Minimum F) :
    ∃ T U tag, Duality false F T U ∧ T.length = F.length ∧ U = F.map tag ∧ Reads false F tag := by
  have l := leastBoth m
  have ok := asRun m.1
  have fr := freshLeast ok l
  obtain ⟨T,_,_,r,tr,_,_,le,_⟩ := transposeTraced ok fr
  have e := Nat.le_antisymm le (l _ _ r)
  have hist := tr e
  obtain ⟨U,V,k,_⟩ := hist
  obtain ⟨tag,h,b⟩ := realize ok fr k.front
  exact ⟨T,U,tag,⟨ok,r,fr,freshLeast r (e.symm ▸ l),noLeaf (tr e),k.front,
    fun x => (traceCount k x).2⟩,e,h,b⟩

def Detail (F : List Gate) (tag : Gate → Mask) : Prop :=
  Reads false F tag ∧
  90 + discount (stage F) F tag ≤ F.length + spill (stage F) F tag ∧
  83 + unused F + credit F tag ≤ F.length + spill (stage F) F tag ∧
  (lostCount false F tag = 0 → 83 + unused F ≤ F.length) ∧
  (F.length ≤ 82 → 0 < lostCount false F tag ∧ 1 + unused F + credit F tag ≤ spill (stage F) F tag) ∧
  (F.length ≤ 76 → 0 < lostCount false F tag ∧ 7 + unused F + credit F tag ≤ spill (stage F) F tag)

theorem details (p : Duality false F T U) (eq : U = F.map tag)
    (b : Reads false F tag) : Detail F tag := by
  have a := mixed83 p eq
  have k := clean83 p eq
  exact ⟨b,mixed90 p eq,a,k,fun _ => ⟨by apply Classical.byContradiction;intro h;have := k (by omega);omega,by omega⟩,
    fun _ => ⟨by apply Classical.byContradiction;intro h;have := k (by omega);omega,by omega⟩⟩

theorem everyMinimum (m : Minimum F) : ∃ tag, Detail F tag := by
  obtain ⟨_,_,tag,p,_,eq,r⟩ := matchAll m
  exact ⟨tag,details p eq r⟩

theorem below88 (h : Computes G) (n : G.length ≤ 87) :
    ∃ F T e a U tag, Ports.Candidate88 F T e a ∧ F.length ≤ G.length ∧
      Conditions false F T U tag ∧ Detail F tag := by
  obtain ⟨F,T,e,a,c,w⟩ := Ports.below88 h n
  obtain ⟨U,tag,s⟩ := c.2.1
  exact ⟨F,T,e,a,U,tag,c,w,s,details s.pair s.tags s.reads⟩

theorem atMost82 (h : Computes G) (n : G.length ≤ 82) :
    ∃ F T e a U tag, Ports.Candidate88 F T e a ∧ F.length ≤ G.length ∧
      Conditions false F T U tag ∧ 0 < lostCount false F tag ∧
      90 + discount (stage F) F tag ≤ F.length + spill (stage F) F tag ∧
      83 + unused F + credit F tag ≤ F.length + spill (stage F) F tag := by
  obtain ⟨F,T,e,a,U,tag,c,w,s,b⟩ := below88 h (by omega)
  exact ⟨F,T,e,a,U,tag,c,w,s,(b.2.2.2.2.1 (by omega)).1,b.2.1,b.2.2.1⟩
#print axioms MC.Cut.Strip.everyMinimum
#print axioms MC.Cut.Strip.atMost82
end MC.Cut.Strip
