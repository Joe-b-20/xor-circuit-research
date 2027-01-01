import JointCertificate
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Strike
open MC.Innovations (sums)
variable {V : Mask → Prop} {f : Mask → Mask} {D W I : Word}

/-- If a relabelled residual gate vanishes or duplicates any retained result,
    that gate costs a purchase. The duplicate may be computed later. -/
theorem charge (p : Minimum F)
    (lin : ∀ g ∈ remnant F B, f (val g) = f g.1 ^^^ f g.2)
    (fix : ∀ y, target B y → f y = y)
    (ok : containsAll (free F B) J)
    (on : ∀ y, port F B y → f y ∈ J.map val ++ free F B)
    (nd : L.Nodup) (sub : L ⊆ remnant F B)
    (drop : ∀ g ∈ L, liveImage (J.map val ++ free F B) f g →
      ∃ h ∈ remnant F B, h ∉ L ∧ f (val h) = f (val g)) :
    L.length ≤ J.length := by
  let T := J.map val ++ free F B
  let K := (remnant F B).filter (liveImage T f)
  let R := K.map (relabel f)
  let A := (remnant F B).filter (fun g => decide (g ∈ L))
  let H := (remnant F B).filter (fun g => !decide (g ∈ L))
  have count : A.length + H.length = (remnant F B).length := by
    have a := (List.filter_append_perm (fun g => decide (g ∈ L)) (remnant F B)).length_eq
    rw [List.length_append] at a
    exact a
  have sold : L.length ≤ A.length :=
    subLen nd (fun _ m => List.mem_filter.mpr ⟨sub m,decide_eq_true m⟩)
  obtain ⟨run,t⟩ := (residualExact p B).1
  obtain ⟨v,m⟩ := transferImage run (f:=f) (T:=T)
    (fun g n x b a => on x ⟨b,g,n,a⟩) lin
  have h : complete F B (R ++ J) := by
    refine ⟨Core.ready ok v,?_⟩
    intro i s b x a
    rw [List.map_append,List.append_assoc]
    rcases List.mem_append.mp (t i s b a) with l|l
    · have y := m _ l
      rw [fix x ⟨i,s,b,a⟩] at y
      exact y
    exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inr l)))
  have z := residual p h
  have d : cost F B (R ++ J) ≤ (H.map (fun h => f (val h)) ++ J.map val).length := by
    apply subLen (newSpec _ _).1
    intro x k
    have y := (((newSpec _ _).2.1 _).mp k).1
    rw [List.map_append] at y
    apply List.mem_append.mpr
    rcases List.mem_append.mp y with u|u
    · left
      obtain ⟨r,a,rfl⟩ := List.mem_map.mp u
      obtain ⟨g,c,rfl⟩ := List.mem_map.mp a
      obtain ⟨b,l⟩ := List.mem_filter.mp c
      have e : f (val g) = val (relabel f g) := lin g b
      by_cases q : g ∈ L
      · obtain ⟨j,n,a,w⟩ := drop _ q l
        exact List.mem_map.mpr ⟨j,List.mem_filter.mpr ⟨n,by simp [a]⟩,w.trans e⟩
      exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨b,by simp [q]⟩,e⟩
    exact .inr u
  have r := splitLength F B
  rw [List.length_append,List.length_map,List.length_map] at d
  unfold alone at z
  omega

/-- Disjoint translated matches, oriented with a residual gate as the first
    endpoint. Ports and the all-zero wire can be used as second endpoints. -/
def Match (F : List Gate) (B : Nat → Bool) (x : Mask) (L : List Gate) : Prop :=
  L.Nodup ∧ L ⊆ remnant F B ∧ ∀ g ∈ L,
    x = g.1 ∨ x = g.2 ∨ val g = x ∨ port F B (val g ^^^ x) ∨
      ∃ h ∈ remnant F B, h ∉ L ∧ val h = val g ^^^ x

theorem matchCharge (p : Minimum F)
    (lin : ∀ g ∈ remnant F B, f (val g) = f g.1 ^^^ f g.2)
    (fix : ∀ y, target B y → f y = y)
    (ok : containsAll (free F B) J)
    (on : ∀ y, port F B y → f y ∈ J.map val ++ free F B)
    (kill : f x = 0) (eq : ∀ y, f (y ^^^ x) = f y)
    (m : Match F B x L) : L.length ≤ J.length := by
  apply charge p lin fix ok on m.1 m.2.1
  intro g s u
  obtain ⟨a,b,d⟩ := of_decide_eq_true u
  rcases m.2.2 g s with rfl|rfl|t|t|⟨h,n,v,w⟩
  · exact (a kill).elim
  · exact (b kill).elim
  · apply False.elim;apply d
    rw [t,kill];simp [free]
  · exact (d (by simpa only [eq] using on _ t)).elim
  exact ⟨h,n,v,by rw [w,eq]⟩

theorem readerMatch (p : Minimum F) (B : Nat → Bool) (x : Mask) :
    Match F B x (Spill.readers F B x) := by
  refine ⟨((gatesND (MinimumValid p).fr).filter _).filter _,fun _ u => (List.mem_filter.mp u).1,?_⟩
  intro g m
  exact (of_decide_eq_true (List.mem_filter.mp m).2).imp_right Or.inl
end Strike
end
end MC.Cut.Strip.Fold.Triad.Core
