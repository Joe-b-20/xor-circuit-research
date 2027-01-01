import EchoSolo
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {U d : Flag}
def every : Flag := fun _ => true

theorem weightAll (L : Word) : wt L every = L.length := by
  rw [wt,List.filter_eq_self.mpr (by intros;rfl)]

theorem complement (L : Word) (f : Flag) :
    wt L (plus every f) + wt L f = L.length := by
  unfold wt
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.filter_cons,List.filter_cons,List.length_cons]
    simp only [plus,every] at ih ⊢
    by_cases a : f x <;> simp [a] <;> omega

theorem upperSum (L : Word) (f h : Flag) :
    wt L (plus f h) + wt L f + wt L h ≤ 2*L.length := by
  unfold wt
  induction L with
  | nil => simp
  | cons x L ih =>
    rw [List.filter_cons,List.filter_cons,List.filter_cons,List.length_cons]
    simp only [plus] at ih ⊢
    by_cases a : f x <;> by_cases b : h x <;> simp [a,b] <;> omega

/-- Near equality in the number of available output positions also
limits amplification. No assumption on the depth of the run is needed. -/
theorem System.upper (c : System F H j T) (p : Link F H j U d f) :
    wt (goals j) f + 2*(band F j).length ≤
      wt (band F j) U + paid F H j d + 2*(goals j).length := by
  obtain ⟨k,m⟩ := c.assign every silent
  have a := c.bound m
  rw [weightAll] at a
  have u := Linked.add m p
  have h : plus silent d = d := by funext x;simp [plus,silent]
  rw [h] at u
  have v := c.code.distance (u.sub c.orig)
  have := complement (band F j) U
  have k := upperSum (goals j) k f
  unfold paid;omega

theorem System.isometry (c : System F H j T) (e : (band F j).length = (goals j).length)
    (p : Link F H j U silent f) : wt (goals j) f = wt (band F j) U := by
  have h := c.upper p
  unfold paid at h;rw [noCharge] at h
  have := c.bound p
  omega

theorem singleWt (n : I.Nodup) (x : Mask) : wt I (unitAt x) ≤ 1 := by
  apply subLen (ys:=[x]) (n.filter _)
  intro y m
  exact List.mem_singleton.mpr (beq_iff_eq.mp (List.mem_filter.mp m).2)

theorem soloMax (q : Exact F T r) (w : Prepared F T H) (s : j ∈ positions)
    (v : seeAt j T = T) (y : Solo j) (e : (band F j).length = 4) :
    (∀ x ∈ band F j, ∀ f, Response F H j x f → wt (goals j) f = 1) ∧
    (∀ x f, Link F H j silent (unitAt x) f → wt (goals j) f ≤ 1) := by
  have u := system q w s v
  have z := ((sizeGoals s).resolve_right (fun t => t.1 y)).2
  constructor
  · intro x m f p
    exact (u.isometry (e.trans z.symm) p).trans
      (Nat.le_antisymm (singleWt (bandND q.valid j) x) (oneWt m))
  intro x f p
  have h := u.upper p
  have n : wt (band F j) silent = 0 := by simp [wt,silent]
  have := chargeOne (H:=H) q s v y x
  omega

end
end MC.Cut.Strip.Echo
