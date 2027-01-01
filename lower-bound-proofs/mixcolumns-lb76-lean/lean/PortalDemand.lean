import PortalKernel
namespace MC.Cut.Strip.Fold.Triad.PortalFour
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h k : Gate} {i j t r s u v w b : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- Projected analogue of the two-stripe residue. Other pure arrivals
are allowed if they disappear under the same projection. -/
structure Gap (F : List Gate) (s u v : Nat) (Y Z : Mask) (ρ : Mask → Mask) : Prop where
  ok : Valid F
  lin : Lin ρ
  us : u ∈ positions
  vs : v ∈ positions
  diff : u ≠ v
  ly : localTo u Y
  lz : localTo v Z
  ny : ρ Y ≠ 0
  nz : ρ Z ≠ 0
  ne : ρ Y ≠ ρ Z
  inside : ∀ a ∈ arrivals F s, ρ (signal F a) = 0 ∨ ρ (signal F a) = ρ Y ^^^ ρ Z
  outside : ∀ j, j ≠ s → ∀ a ∈ arrivals F j, ρ (signal F a) = 0

namespace Gap
variable (q : Gap F s u v Y Z ρ)
include q

theorem visible (a : i ∈ positions) (h : seeAt i (ρ Y ^^^ ρ Z) = ρ Y ^^^ ρ Z) :
    Portals.view i u ∧ Portals.view i v := by
  have ny := q.ny;have nz := q.nz;have ne := q.ne
  have o : seeAt i (ρ Y) ^^^ seeAt i (ρ Z) = ρ Y ^^^ ρ Z := by unfold seeAt at h ⊢;bv_decide
  rw [q.lin.comm _ a,q.lin.comm _ a,viewLaw a q.us q.ly,viewLaw a q.vs q.lz] at o
  have := q.lin.zero
  split at o <;> split at o <;> first | exact ⟨by assumption,by assumption⟩ | exfalso;bv_decide

theorem blind (a : i ∈ positions) (h : Flow.rest i x = ρ Y ^^^ ρ Z) :
    ¬Portals.view i u ∧ ¬Portals.view i v := by
  have ny := q.ny;have nz := q.nz;have ne := q.ne
  have o : seeAt i (ρ Y) ^^^ seeAt i (ρ Z) = 0 := by unfold Flow.rest seeAt at h;unfold seeAt;bv_decide
  rw [q.lin.comm _ a,q.lin.comm _ a,viewLaw a q.us q.ly,viewLaw a q.vs q.lz] at o
  have := q.lin.zero
  split at o <;> split at o <;> first | exact ⟨by assumption,by assumption⟩ | exfalso;bv_decide

theorem rest (a : i ∈ positions) (e : block i = s)
    (m : x ∈ wires F) (n : x ∉ stage F) (h : usedAt F i x) :
    Flow.rest i (ρ x) = 0 ∨ Flow.rest i (ρ x) = ρ Y ^^^ ρ Z := by
  have D : Space (fun w => ρ w = 0 ∨ ρ w = ρ Y ^^^ ρ Z) := by
    refine ⟨.inl q.lin.zero,?_⟩
    intro x y k l;rw [q.lin.linear];bv_decide
  have l := Portals.span q.ok D q.inside _ a e _ m h n
  unfold Flow.rest at l ⊢;rw [q.lin.linear,←q.lin.comm _ a] at l
  exact l

theorem aligned : Aligned F ρ := by
  intro x m n i a j b h k e
  by_cases w : block i = s
  · have same {i j} (a : i ∈ positions) (b : j ∈ positions) (e : block i = block j)
        (o : Flow.rest i (ρ x) = ρ Y ^^^ ρ Z) (g : Flow.rest j (ρ x) = 0) : False := by
      have y := q.blind a o
      have z : seeAt j (ρ Y ^^^ ρ Z) = ρ Y ^^^ ρ Z := by unfold Flow.rest seeAt at *;bv_decide
      have r := q.visible b z
      exact (crossing _ a _ b _ q.us _ q.vs q.diff y.1 y.2 r.1 r.2).1 e
    rcases q.rest a w m n h with o|o <;> rcases q.rest b (e.symm.trans w) m n k with g|g
    · unfold Flow.rest at *;bv_decide
    · exact (same b a e.symm g o).elim
    · exact (same a b e o g).elim
    unfold Flow.rest at *;bv_decide
  exact (q.lin.fit q.ok (q.outside _ w) a rfl m n h).trans
    (q.lin.fit q.ok (q.outside _ w) b e.symm m n k).symm

theorem cross (m : splitUse F s ρ x) (nz : x ≠ 0) :
    options s u v ∧ localTo (shared s u v) x := by
  obtain ⟨i,a,k,z,w,n,h,c,r,rfl⟩ := m
  obtain ⟨j,b,e,g⟩ := (hasOther a k n h c).2.2
  have j1 := q.lin.fit q.ok (q.outside _ e) b rfl w n g
  have r1 : Flow.rest i (ρ z) = ρ Y ^^^ ρ Z := by
    apply (q.rest a k w n h).resolve_left
    intro y;apply r;unfold Flow.rest at y;bv_decide
  have o := q.blind a r1
  have visible : seeAt j (ρ Y ^^^ ρ Z) = ρ Y ^^^ ρ Z := by
    unfold Flow.rest seeAt at r1;unfold seeAt at j1 ⊢;bv_decide
  have y := q.visible b visible
  have gap : Lens.window i &&& Lens.window j ≠ 0 := by
    unfold seeAt at nz j1;bv_decide
  have law := (crossing _ a _ b _ q.us _ q.vs q.diff o.1 o.2 y.1 y.2).2 gap
  rw [k] at law
  refine ⟨law.1,?_⟩
  obtain ⟨_,m⟩ := law;unfold localTo at m ⊢;unfold seeAt at j1 ⊢;bv_decide

theorem need {n : Nat} (small : F.length ≤ 76) (b : Build [] P)
    (im : Images F P ρ) (fix : Repair P ρ n) (cost : Bundle.totalCost P + n ≤ kept F + 10)
    (save : 2 ≤ (F.filter (freeMap F ρ)).length)
    (h : localTo (shared s u v) x) (k : localTo (shared s u v) y) :
    ∃ z, splitUse F s ρ z ∧ z ∉ top P ∧ z ≠ x ∧ z ≠ y := by
  apply Classical.byContradiction;intro no
  obtain ⟨Q,w,inc,xx,yy,c⟩ := keepPair b (keyIn s u v) h k
  have border : Border F ρ Q := by
    intro g mg ng i a x1 side n h neq
    obtain ⟨m,m'⟩ := parents q.ok mg
    obtain ⟨z,z'⟩ := q.ok.closed _ mg _ a.1 a.2.1
    have mx : x1 ∈ wires F := by rcases side with rfl|rfl <;> assumption
    have ux : usedAt F i x1 := by rcases side with rfl|rfl <;> assumption
    have eq : block i = s := by
      apply Classical.byContradiction;intro nk
      exact neq (q.lin.fit q.ok (q.outside _ nk) a.1 rfl mx n ux)
    have m1 : splitUse F s ρ (seeAt i (ρ x1)) := ⟨_,a.1,eq,_,mx,n,ux,h,neq,rfl⟩
    apply Classical.byContradiction;intro bad
    exact no ⟨_,m1,fun t => bad (inc t),fun e => bad (e.symm ▸ xx),fun e => bad (e.symm ▸ yy)⟩
  have rep : Repair Q ρ n := fun R c l => fix R c (inc.trans l)
  obtain ⟨S,ok,z⟩ := account (N:=11) q.ok q.lin w (fun _ h => inc (im _ h))
    q.aligned border rep (by omega)
  have := Bundle.cost88 ok;omega

theorem demand {n : Nat} (small : F.length ≤ 76) (b : Build [] P)
    (im : Images F P ρ) (fix : Repair P ρ n) (cost : Bundle.totalCost P + n ≤ kept F + 10)
    (save : 2 ≤ (F.filter (freeMap F ρ)).length) :
    options s u v ∧ ∃ L : Word, L.Nodup ∧ L.length = 3 ∧
      ∀ x ∈ L, splitUse F s ρ x ∧ localTo (shared s u v) x ∧ x ∉ top P := by
  have l : localTo (shared s u v) 0 := by simp [localTo]
  have info (x) (m : splitUse F s ρ x) (n : x ∉ top P) :=
    q.cross m (fun e => n (e.symm ▸ (show (0:Mask) ∈ top P from List.mem_cons_self)))
  obtain ⟨x,m,nx,_⟩ := q.need small b im fix cost save l l
  obtain ⟨op,lx⟩ := info x m nx
  obtain ⟨y,h,ny,yx,_⟩ := q.need small b im fix cost save lx lx
  have ly := (info y h ny).2
  obtain ⟨z,k,nz,zx,zy⟩ := q.need small b im fix cost save lx ly
  have lz := (info z k nz).2
  refine ⟨op,[z,y,x],by simp [yx,zx,zy],rfl,?_⟩
  intro v a;simp at a;rcases a with rfl|rfl|rfl <;> exact ⟨by assumption,by assumption,by assumption⟩
end Gap
end
end MC.Cut.Strip.Fold.Triad.PortalFour
