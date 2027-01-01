import PortalsPick
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}

def revise (F : List Gate) (f : TestBit) (A : Mask) (i : Nat) (x : Mask) :=
  seeAt i x ^^^ (if label F f i x then A else 0)

theorem imageEq (l : Linear f) (u : j ∈ usesAt F h)
    (z : f (Flow.incoming F j h) = false) :
    revise F f A j (val h) = revise F f A j h.1 ^^^ revise F f A j h.2 := by
  have eq : seeAt j (val h) = seeAt j h.1 ^^^ seeAt j h.2 := (Lens.linear j h).symm
  simp only [revise,rule l u,z,eq]
  by_cases d : label F f j h.1 <;> by_cases e : label F f j h.2 <;>
    simp [d,e] <;> bv_decide

theorem noEffect (l : Linear f) (m : x ∈ stage F) :
    revise F f A i x = seeAt i x := by
  simp only [revise,label,residue,if_pos m,l.zero,Bool.false_eq_true,↓reduceIte];simp

theorem Picks.killed (c : Picks F r f i g) :
    revise F f (seeAt i (val g)) i (val g) = 0 := by
  simp [revise,c.start]

theorem Picks.legal (c : Picks F r f i g) :
    Legal F (atBlock r) (revise F f (seeAt i (val g))) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro j s _ x m
    rw [noEffect c.lin m]
    exact (ordinary c.valid whole).start _ s trivial _ m
  · intro j s _ x m
    have e := dest s m
    have y : residue F j x = 0 := by rw [residue];split <;> simp [Flow.rest,e]
    simp only [revise,label,y,c.lin.zero,Bool.false_eq_true,↓reduceIte,e];simp
  · intro j s o d x m u n
    obtain ⟨v,z⟩ := (ordinary c.valid whole).handoff _ s trivial d _ m u n
    have b := movedLabel F f j x
    rw [place,if_pos ⟨d,m⟩] at b
    constructor
    · simp only [revise,v,b]
    rw [revise];split
    next l => have := c.safe o d m u n l;bv_decide
    simpa using z
  intro h m j u o n _ _
  apply imageEq c.lin u
  apply Bool.eq_false_iff.mpr;intro y
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (c.only j h m u o y)
  exact n c.killed

theorem importLost (p : Valid F) (l : Linear f) (e : a ∈ arrivals F r) (A : Mask) :
    ¬Flow.active F (revise F f A) a.1 a.2 := by
  obtain ⟨m,u,_,w⟩ := arrival.mp e
  obtain ⟨t,b⟩ := bitOf w
  have z (x) (y : x ∈ stage F) (d : awayAt a.1 t) (v : x.getLsbD t) :
      revise F f A a.1 x = 0 := by
    rw [noEffect l y]
    apply Classical.byContradiction;intro h
    exact Trail.visible (Lens.intact (List.mem_filter.mp u).1 ((stageInfo p.fr).2.2.1 _ y) h) v d
  obtain ⟨_,_,d,h⟩ := (portBit p m u).mp b
  rcases h with ⟨y,k⟩|⟨y,k⟩ <;> simp [Flow.active,tax,z _ y d k]

end
end MC.Cut.Strip.Portals
