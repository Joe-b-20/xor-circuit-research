import PairEdit
namespace MC.Cut.Strip.RankEdit.Pair
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Kind
set_option maxHeartbeats 6400000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G Q D : List Gate} {g : Gate} {X Y x y : Mask} {i j t w : Nat}
variable {A B : Board} {ρ : Mask → Mask} {I J : Word} {u v : Nib} {P : Bundle.Plan}
open Routes Lens Flow Trail Portals Harbor

def plane (a b z : Mask) := z=0 ∨ z=a ∨ z=b ∨ z=a ^^^ b
theorem closePlane {a b z t : Mask} (u : plane a b z) (v : plane a b t) :
    plane a b (z ^^^ t) := by unfold plane at *;bv_decide

/-- An empty intersection leaves at most the two exceptional inputs. -/
theorem joint (q : Duo F X Y w) (a : i ∈ positions) (b : j ∈ positions) (c : t ∈ positions)
    (h : Lens.window i &&& Lens.window j &&& Lens.window t = 0)
    (m : x ∈ wires F) (n : x ∉ stage F) (u : usedAt F i x) (v : usedAt F j x)
    (r : usedAt F t x) : plane X Y x := by
  let P := fun y => y ∉ stage F → usedAt F i y → usedAt F j y → usedAt F t y → plane X Y y
  suffices P x from this n u v r
  apply ancestors (P:=P) q.p.ok.1 _ _ m
  · exact fun _ s _ o => (o ((stageInfo q.p.fr).1 s)).elim
  intro g l l1 l2 k s1 s2 s3
  obtain ⟨a₁,a₂⟩ := q.p.closed _ l _ a s1
  obtain ⟨b₁,b₂⟩ := q.p.closed _ l _ b s2
  obtain ⟨c₁,c₂⟩ := q.p.closed _ l _ c s3
  have one (z) (side : z=g.1 ∨ z=g.2) (ih : P z) (i1 : usedAt F i z)
      (i2 : usedAt F j z) (i3 : usedAt F t z) : plane X Y z := by
    by_cases d : z ∈ stage F
    · by_cases e : Fits F (val g) z
      · have y1 := e _ a s1;have y2 := e _ b s2;have y3 := e _ c s3
        left; unfold seeAt at y1 y2 y3;bv_decide
      rcases q.limits _ l k _ side ⟨d,e⟩ with eq|eq
      · exact .inr (.inl eq)
      exact .inr (.inr (.inl eq))
    exact ih d i1 i2 i3
  exact closePlane (one _ (.inl rfl) l1 a₁ b₁ c₁) (one _ (.inr rfl) l2 a₂ b₂ c₂)

def xTag (F : List Gate) (X Y : Mask) (i : Nat) (g : Gate) :=
  val g ∉ stage F ∧ val g ≠ 0 ∧ val g ≠ X ^^^ Y ∧
    (cutX F X Y g g.1 ∨ cutX F X Y g g.2) ∧ usedAt F i (val g)
def yTag (F : List Gate) (X Y : Mask) (g : Gate) :=
  val g ∉ stage F ∧ (val g = X ^^^ Y ∨ cutY F Y g g.1 ∨ cutY F Y g g.2)
def seenX (F : List Gate) (X Y : Mask) (i : Nat) := ∃ g ∈ F, xTag F X Y i g
def seenY (F : List Gate) (X Y : Mask) := ∃ g ∈ F, yTag F X Y g

theorem impossible (q : Duo F X Y w) (m : g ∈ F) (a : i ∈ positions) (b : j ∈ positions)
    (u : xTag F X Y i g) (v : usedAt F j (val g))
    (geom : ∀ k ∈ positions, stripe 7 &&& Lens.window k ≠ stripe 7 →
        Lens.window i &&& Lens.window j &&& Lens.window k = 0) : False := by
  obtain ⟨n,z,d,l,h⟩ := u
  have f : ¬Fits F (val g) X := l.elim (fun r => r.2) (fun r => r.2)
  apply f
  intro k s p
  by_cases e : stripe 7 &&& Lens.window k = stripe 7
  · have r := q.sx;unfold localTo at r;unfold seeAt; bv_decide
  have w := joint q a b s (geom k s e) (tailVal (List.mem_map_of_mem m)) n h v p
  rcases w with o|o|o|o
  · exact (z o).elim
  · exact (n (o.symm ▸ q.ax)).elim
  · exact (n (o.symm ▸ q.ay)).elim
  exact (d o).elim

theorem noZero (q : Duo F X Y w) : ¬seenX F X Y 0 := by
  rintro ⟨g,m,u⟩
  exact impossible q m (by decide : 0 ∈ positions) (by decide : 0 ∈ positions)
    u u.2.2.2.2 (by native_decide)

theorem sep (q : Duo F X Y w) (m : g ∈ F) (u : xTag F X Y 3 g)
    (v : xTag F X Y 7 g) : False :=
  impossible q m (by decide : 3 ∈ positions) (by decide : 7 ∈ positions)
    u v.2.2.2.2 (by native_decide)

theorem splitXY (q : Duo F X Y w) (u : xTag F X Y i g) (v : yTag F X Y g) : False := by
  obtain ⟨n,_,d,e,_⟩ := u
  have ne : val g ≠ X := fun k => n (k.symm ▸ q.ax)
  have a := q.ofX;have b := q.nx
  have l : (g.1=X ∨ g.1=X ^^^ Y) ∨ (g.2=X ∨ g.2=X ^^^ Y) :=
    e.imp (fun r => r.1) (fun r => r.1)
  have r : g.1=Y ∨ g.2=Y := (v.2.resolve_left d).imp (fun r => r.1) (fun r => r.1)
  unfold val at d ne;bv_decide

end
end MC.Cut.Strip.RankEdit.Pair
