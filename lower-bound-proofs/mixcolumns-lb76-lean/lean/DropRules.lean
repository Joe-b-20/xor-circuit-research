import DropStep
import DropMixed
import DropRepair
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

variable {cut : Bool}

def ask (F : List Gate) (ρ : Mask → Mask) (s k i : Nat) (x : Mask) :=
  Active F ρ x i ∧ (block i = s → ¬localTo k (seeAt i (ρ x)))

def img (ρ : Mask → Mask) (s k : Nat) (cut : Bool) (i : Nat) (x : Mask) :=
  if cut then trim s k i (seeAt i (ρ x)) else seeAt i (ρ x)

def saved (F : List Gate) (ρ : Mask → Mask) (s k : Nat) (cut : Bool) (g : Gate) :=
  freeMap F ρ g || (cut && decide (Mixed F ρ s k g))

structure Setting (F : List Gate) (ρ : Mask → Mask) (s k : Nat) : Prop where
  ok : Valid F
  lin : Lin ρ
  al : Aligned F ρ
  ks : k ∈ positions
  only : ∀ g ∈ F, Mixed F ρ s k g → ∀ j, Active F ρ (val g) j → block j = s

theorem distinctViews (q : Setting F ρ s k) (a : ask F ρ s k i x)
    (b : ask F ρ s k j x) (e : block i ≠ block j) :
    img ρ s k cut i x = ρ x := by
  have c : Across F x := ⟨_,a.1.1,_,b.1.1,a.1.2.1,b.1.2.1,e⟩
  have h := a.1.2.2 c
  have m := Flow.overlap a.1.1 b.1.1 e (b.1.2.2 c)
  rw [h] at m
  unfold img trim;rw [h]
  by_cases w : block i = s
  · have z := a.2 w;rw [h] at z
    have zero : nib k (ρ x) = 0 := Classical.byContradiction (fun t => z (singleOK m _ q.ks t))
    have i0 : ρ x &&& stripe k = 0 := by
      simpa using MC.Cut.extract k q.ks (ρ x) 0 (zero.trans (nib0 _).symm)
    rw [if_pos w];unfold erase;split <;> bv_decide
  simp [w]


theorem together (q : Setting F ρ s k) (m : g ∈ F)
    (a : ask F ρ s k i (val g)) (b : ask F ρ s k j (val g)) (e : block i ≠ block j) :
    (¬ask F ρ s k i g.1 ∧ ¬ask F ρ s k i g.2) ∨
    (¬ask F ρ s k j g.1 ∧ ¬ask F ρ s k j g.2) ∨
    (∀ x, x = g.1 ∨ x = g.2 → (ask F ρ s k i x ∧ ask F ρ s k j x) ∨ img ρ s k cut i x = 0) := by
  have ac : Across F (val g) := ⟨_,a.1.1,_,b.1.1,a.1.2.1,b.1.2.1,e⟩
  obtain ⟨p1,p2⟩ := q.ok.closed _ m _ a.1.1 a.1.2.1
  obtain ⟨p3,p4⟩ := q.ok.closed _ m _ b.1.1 b.1.2.1
  have c1 : Across F g.1 := ⟨_,a.1.1,_,b.1.1,p1,p3,e⟩
  have c2 : Across F g.2 := ⟨_,a.1.1,_,b.1.1,p2,p4,e⟩
  have eq := q.lin.linear g.1 g.2
  change ρ (val g) = _ at eq
  have same (r) (w : ask F ρ s k r (val g)) :
      seeAt r (ρ g.1) = ρ g.1 ↔ seeAt r (ρ g.2) = ρ g.2 := by
    have z := w.1.2.2 ac
    unfold seeAt at z ⊢;bv_decide
  by_cases l : seeAt i (ρ g.1) = ρ g.1
  · by_cases t : seeAt j (ρ g.1) = ρ g.1
    · right;right;intro x d
      have vi : seeAt i (ρ x) = ρ x := by
        rcases d with rfl|rfl;exact l;exact (same i a).mp l
      have vj : seeAt j (ρ x) = ρ x := by
        rcases d with rfl|rfl;exact t;exact (same j b).mp t
      by_cases z : ρ x = 0
      · right;unfold img trim;rw [vi,z];split <;> simp [erase]
      left
      have ui : usedAt F i x := by rcases d with rfl|rfl <;> assumption
      have uj : usedAt F j x := by rcases d with rfl|rfl <;> assumption
      exact ⟨⟨⟨a.1.1,ui,fun _ => vi⟩,fun f h => a.2 f (mixedOverlap a.1.1 b.1.1 e q.ks vj
        (b.1.2.2 ac) h (vi.symm ▸ z))⟩,
        ⟨⟨b.1.1,uj,fun _ => vj⟩,fun f h => b.2 f (mixedOverlap b.1.1 a.1.1 e.symm q.ks vi
        (a.1.2.2 ac) h (vj.symm ▸ z))⟩⟩
    exact .inr (.inl ⟨fun h => t (h.1.2.2 c1),fun h => t ((same _ b).mpr (h.1.2.2 c2))⟩)
  exact .inl ⟨fun h => l (h.1.2.2 c1),fun h => l ((same _ a).mpr (h.1.2.2 c2))⟩

theorem Setting.rules (q : Setting F ρ s k) (cut : Bool) :
    Rules F ρ (ask F ρ s k) (img ρ s k cut) (saved F ρ s k cut) := by
  refine ⟨q.ok,?_,?_,fun h => ⟨h.1.1,h.1.2.1⟩,fun a b e => distinctViews q a b e,
    fun m a b e => together q m a b e,?_,?_⟩
  · intro i x y
    unfold img trim;rw [q.lin.linear];unfold erase seeAt;split <;> first | split <;> bv_decide | bv_decide
  · intro i _ x;unfold img trim erase seeAt;split <;> first | split <;> bv_decide | bv_decide
  · intro x i j m n a b e
    have h := q.al _ m n _ a.1.1 _ b.1.1 a.1.2.1 b.1.2.1 e
    unfold img trim;rw [h,e]
  intro g m d
  simp only [saved,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at d
  rcases d with d|⟨dc,d⟩
  · obtain ⟨n,w⟩ := of_decide_eq_true d
    have zero (x) (i) (e : ρ x = 0) : img ρ s k cut i x = 0 := by
      unfold img trim;rw [e];split <;> simp [erase,seeAt]
    exact ⟨n,fun i _ => w.imp (zero _ i) (fun v => v.imp (zero _ i) (zero _ i))⟩
  refine ⟨d.1,?_⟩
  intro i a
  have r := q.only g m d _ a.1
  obtain ⟨_,j,b,w,u,_,x,side,n,y,_⟩ := d
  obtain ⟨p1,p2⟩ := q.ok.closed _ m _ a.1.1 a.1.2.1
  obtain ⟨p3,p4⟩ := q.ok.closed _ m _ b u
  obtain ⟨p5,p6⟩ := parents q.ok m
  have same := q.al x (by rcases side with rfl|rfl <;> assumption) n _ a.1.1 _ b
    (by rcases side with rfl|rfl <;> assumption) (by rcases side with rfl|rfl <;> assumption) (r.trans w.symm)
  have z : img ρ s k cut i x = 0 := by
    unfold img trim;rw [if_pos dc,if_pos r,same];unfold localTo at y;unfold erase;bv_decide
  rcases side with rfl|rfl
  · exact .inl z
  exact .inr (.inl z)

end
end MC.Cut.Strip.Fold.Triad.Drop
