import ArchRank
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
variable {s : Nat} {a d : Spot} {f u v : Nib} {D : BitVec 16}
variable {W : Mask → Prop}

open Classical
variable {w : Nat} {X Y : Mask}
namespace Bridge
/-- A nonzero incoming contribution from one stage operand of a charged gate. -/
def Foreign (F : List Gate) (x : Mask) :=
  x ≠ 0 ∧ ∃ r, ∃ a ∈ arrivals F r, rawIn F a.1 a.2.1 = x ∨ rawIn F a.1 a.2.2 = x

theorem foreignInfo (p : Valid F) (h : Foreign F x) :
    x ∈ stage F ∧ (∃ t ∈ positions, localTo t x) ∧ 1 ≤ (chargedArms F x).length := by
  obtain ⟨z,r,a,m,l⟩ := h
  have y := (List.mem_filter.mp (arrival.mp m).2.1).1
  have k (u) (d : rawIn F a.1 u = x) : u ∈ stage F ∧ u = x := by
    obtain ⟨g,e⟩ := (rawCases p y u).resolve_left (fun k => z (d.symm.trans k))
    exact ⟨g,e.symm.trans d⟩
  have v : x ∈ stage F ∧ readsMask a.2 x := by
    rcases l with h|h
    · obtain ⟨m,e⟩ := k _ h;exact ⟨e ▸ m,.inl e⟩
    obtain ⟨m,e⟩ := k _ h;exact ⟨e ▸ m,.inr e⟩
  have n : a.2 ∈ chargedArms F x := List.mem_filter.mpr
    ⟨(arrival.mp m).1,decide_eq_true ⟨nonstage (arrival.mp m).2.1,v.2⟩⟩
  exact ⟨v.1,laneStage p v.1 z,List.length_pos_of_mem n⟩

theorem existsForeign (p : Valid F) (l : F.length ≤ 87) : ∃ x, Foreign F x := by
  obtain ⟨r,a,m⟩ := someArrival p l
  by_cases e : rawIn F a.1 a.2.1 = 0
  · refine ⟨_,?_,r,a,m,.inr rfl⟩
    intro y;apply (arrival.mp m).2.2.2;simp [Flow.incoming,e,y]
  exact ⟨_,e,r,a,m,.inl rfl⟩

theorem planeOf (z : ∀ x, Foreign F x → plane X Y x) : InPlane F X Y := by
  intro r a m
  apply (planeSpace X Y).2
  · by_cases d : rawIn F a.1 a.2.1 = 0
    · exact .inl d
    exact z _ ⟨d,r,a,m,.inl rfl⟩
  by_cases d : rawIn F a.1 a.2.2 = 0
  · exact .inl d
  exact z _ ⟨d,r,a,m,.inr rfl⟩

theorem oneForeign (p : Valid F) (s : t ∈ positions) (u : localTo t X)
    (m : Foreign F X) (k : ∀ x, Foreign F x → x = X) :
    89 ≤ F.length + price t (nib t X) := by
  obtain ⟨x,_,a⟩ := foreignInfo p m
  have g : Global F t X := by
    refine ⟨p,x,s,u,m.1,?_⟩
    have z : InPlane F X X := planeOf fun _ h => .inr (.inl (k _ h))
    intro i d h
    have n0 : signal F d ≠ 0 := (arrival.mp h).2.2.2
    rcases z _ _ h with e|e|e|e
    · contradiction
    · exact e
    · exact e
    exact (n0 (by simpa using e)).elim
  have := linePrice g;omega

def Independent3 (F : List Gate) := ∃ X Y Z,
  Foreign F X ∧ Foreign F Y ∧ Foreign F Z ∧ X ≠ Y ∧ ¬plane X Y Z

theorem rankOrSeven (p : Valid F) (l : F.length ≤ 79) :
    Independent3 F ∨ ∃ X, Foreign F X ∧ localTo 7 X := by
  by_cases hi : Independent3 F
  · exact .inl hi
  right;apply Classical.byContradiction;intro z
  obtain ⟨X,m⟩ := existsForeign p (by omega)
  obtain ⟨x,⟨t,a,u⟩,_⟩ := foreignInfo p m
  have nt : t ≠ 7 := by intro h;subst t;exact z ⟨X,m,u⟩
  by_cases h : ∃ Y, Foreign F Y ∧ X ≠ Y
  · obtain ⟨Y,n,d⟩ := h
    obtain ⟨y,⟨w,b,v⟩,_⟩ := foreignInfo p n
    have nw : w ≠ 7 := by intro h;subst w;exact z ⟨Y,n,v⟩
    have o : InPlane F X Y := planeOf (by
      intro Z g;apply Classical.byContradiction;intro k;exact hi ⟨X,Y,Z,m,n,g,d,k⟩)
    have := ordinary80 p a b u v x y m.1 n.1 nt nw o;omega
  have j := oneForeign p a u m (fun y n => Classical.byContradiction fun d => h ⟨_,n,Ne.symm d⟩)
  rw [price,if_neg nt] at j;omega
end Bridge

end
end MC.Cut.Strip.Fold
