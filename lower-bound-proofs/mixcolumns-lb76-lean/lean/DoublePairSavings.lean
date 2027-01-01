import DoublePairEdit
namespace MC.Cut.Strip.Fold.Triad.Both
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r w : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {a b : Spot}

def Reject (F : List Gate) (x : Mask) (g : Gate) :=
  (x = g.1 ∨ x = g.2) ∧ ¬Fits F (val g) x

theorem seek (q : Data F X Y) (m : g ∈ F) (n : val g ∉ stage F)
    (p : i ∈ positions) (u : usedAt F i (val g)) (h : seeAt i (val g) ≠ val g) :
    ∃ z ∈ F, ¬base F X Y (val z) ∧ Reject F (val g) z := by
  obtain ⟨t,a,b⟩ := getBit h
  let j := place F (val g) i
  have e : Mark F t (j,g) := ⟨m,charged p u n,moved a,b⟩
  obtain ⟨z,mz,v,w,side,_⟩ := successor q.ok e
  refine ⟨_,mz,?_,side,?_⟩
  · intro d
    have o := q.parents _ mz d
    rcases side with s|s
    · exact n (s.symm ▸ o.1)
    exact n (s.symm ▸ o.2)
  intro fit
  have f := fit _ (List.mem_filter.mp v).1 (Trail.used v)
  have a1 := (restBit (x:=val g)).mpr ⟨w,b⟩
  simp [Flow.rest,f] at a1

theorem Data.reject (q : Data F X Y) (h : x = X ∨ x = Y) :
    ∃ z ∈ F, ¬base F X Y (val z) ∧ Reject F x z := by
  have n : x ∉ stage F := by
    rcases h with rfl|rfl
    · obtain ⟨_,_,m⟩ := q.sx;exact m.out
    obtain ⟨_,_,m⟩ := q.sy;exact m.out
  obtain ⟨g,m,rfl,i,p,u,v⟩ := q.origin _ h
  exact seek q m n p u v

theorem rejected (d : ¬base F X Y (val g)) (x : Mask)
    (h : Reject F x g) (z : edge F X Y ρ g x = 0) : skipGate F X Y ρ g := by
  apply decide_eq_true
  refine ⟨d,?_⟩
  rcases h.1 with e|e
  · exact .inl (e ▸ z)
  exact .inr (e ▸ z)

theorem Rewrite.two (q : Data F X Y) (e : Rewrite F X Y ρ) :
    2 ≤ save F X Y ρ := by
  obtain ⟨g,m,n,l⟩ := q.reject (.inl rfl)
  obtain ⟨h,o,t,r⟩ := q.reject (.inr rfl)
  have eg : edge F X Y ρ g X = 0 := if_pos ⟨.inr (.inl rfl),l.2⟩
  have eh : edge F X Y ρ h Y = 0 := if_pos ⟨.inr (.inr rfl),r.2⟩
  have main (z) (mz : z ∈ F) (d : g ≠ z) (e : skipGate F X Y ρ z) :
      2 ≤ save F X Y ρ := by
    have u := rejected n X l eg
    exact subLen (xs:=[g,z]) (by simp [d]) (ys:=F.filter (skipGate F X Y ρ)) (by
      intro c k;rcases List.mem_cons.mp k with rfl|k
      · exact List.mem_filter.mpr ⟨m,u⟩
      rw [List.mem_singleton.mp k]
      exact List.mem_filter.mpr ⟨mz,e⟩)
  by_cases d : g = h
  case neg => exact main _ o d (rejected t Y r eh)
  subst h
  have ne := q.ne
  have ax := l.1
  have ay := r.1
  have both : (g.1 = X ∧ g.2 = Y) ∨ (g.1 = Y ∧ g.2 = X) := by bv_decide
  have ze : ρ (val g) = 0 := by
    rw [e.rule _ m n,merge]
    rcases both with ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b,eg,eh] <;> rfl
  have miss : ∃ i ∈ positions, usedAt F i (val g) ∧ seeAt i X ≠ X := by
    apply Classical.byContradiction;intro no;apply l.2
    intro i p v;exact Classical.byContradiction fun h => no ⟨i,p,v,h⟩
  obtain ⟨i,p,u,w⟩ := miss
  have pass (x) (s : x = g.1 ∨ x = g.2) : usedAt F i x := by
    rcases s with rfl|rfl
    · exact (q.ok.closed _ m _ p u).1
    exact (q.ok.closed _ m _ p u).2
  have sx := (q.split _ p _ (.inl rfl) (pass _ ax)).resolve_right w
  have sy := q.split _ p _ (.inr rfl) (pass _ ay)
  have ng : seeAt i (val g) ≠ val g := by
    unfold val;unfold seeAt at w sx sy ⊢;bv_decide
  obtain ⟨z,mz,dz,h⟩ := seek q m (fun k => n (.inl k)) p u ng
  refine main _ mz ?_ (rejected dz _ h (by unfold edge;split <;> simp [ze]))
  intro eq;subst z
  rcases h.1 with a|a <;> apply n <;> right <;> bv_decide

end
end MC.Cut.Strip.Fold.Triad.Both
