import EchoFour
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {U d k : Flag} {z : Mask}
abbrev paid (F H : List Gate) (j : Nat) (d : Flag) :=
  charge (Bundle.supply (model F H) j) (band F j).contains d (jobs (model F H) j)

abbrev Response (F H : List Gate) (j : Nat) (x : Mask) (f : Flag) :=
  Link F H j (unitAt x) silent f

theorem runAdd (p : Link F H j U silent f) (h : Link F H j silent d k) :
    Link F H j U d (plus f k) := by
  have s := Linked.add p h
  have a : plus U silent = U := by funext x;simp [plus,silent]
  have t : plus silent d = d := by funext x;simp [plus,silent]
  rw [a,t] at s;exact s

theorem lower {L : Word} (y : J.Nodup) (h : J ⊆ L) (w : ∀ x ∈ J, U x) :
    J.length ≤ wt L U :=
  subLen y (fun x m => List.mem_filter.mpr ⟨h m,w x m⟩)

theorem System.test (c : System F H j T) (s : (goals j).length = 4)
    (p : Link F H j U silent f) (m : Link F H j silent d k)
    {n : Nat} (w : paid F H j d ≤ n) :
    wt (band F j) U ≤ count4 (sig (goals j) f ^^^ sig (goals j) k) + n := by
  have a := c.code.distance (Linked.sub (runAdd p m) c.orig)
  rw [←sigAdd s,sigWt s];unfold paid at w;omega

theorem oneWt (m : x ∈ I) : 1 ≤ wt I (unitAt x) :=
  lower (J:=[x]) (by simp) (by simpa) (by simp [unitAt])

theorem twoWt (m : x ∈ I) (l : y ∈ I) (a : x ≠ y) :
    2 ≤ wt I (plus (unitAt x) (unitAt y)) :=
  lower (J:=[x,y]) (by simp [a]) (by simp [m,l])
    (by simp [unitAt,plus,a,Ne.symm a])

theorem threeWt (m : x ∈ I) (l : y ∈ I) (t : z ∈ I) (a : x ≠ y) (b : x ≠ z) (e : y ≠ z) :
    3 ≤ wt I (plus (plus (unitAt x) (unitAt y)) (unitAt z)) :=
  lower (J:=[x,y,z]) (by simp [a,b,e]) (by simp [m,l,t])
    (by simp [unitAt,plus,beq_eq_false_iff_ne.mpr a,beq_eq_false_iff_ne.mpr b,beq_eq_false_iff_ne.mpr e,
      beq_eq_false_iff_ne.mpr a.symm,beq_eq_false_iff_ne.mpr b.symm,beq_eq_false_iff_ne.mpr e.symm])

structure Triple (F H : List Gate) (j : Nat) (x y z : Mask) (a b c : Flag) : Prop where
  left : x ∈ band F j
  mid : y ∈ band F j
  right : z ∈ band F j
  xy : x ≠ y
  xz : x ≠ z
  yz : y ≠ z
  first : Response F H j x a
  second : Response F H j y b
  third : Response F H j z c

variable {a b c : Flag}

theorem Triple.passTest (r : System F H j T) (s : (goals j).length = 4)
    (p : Triple F H j x y z a b c) (m : Link F H j silent d k)
    {n : Nat} (w : paid F H j d ≤ n) :
    pass3 (sig (goals j) a) (sig (goals j) b) (sig (goals j) c) (sig (goals j) k) n := by
  have h {f U : Flag} (u : Link F H j U silent f) := r.test s u m w
  have ab := Linked.sum p.first p.second
  have a1 := h ab
  have b1 := h (Linked.sum p.first p.third)
  have c1 := h (Linked.sum p.second p.third)
  have d1 := h (Linked.sum ab p.third)
  simp only [sigAdd s] at a1 b1 c1 d1
  exact decide_eq_true ⟨Nat.le_trans (oneWt p.left) (h p.first),
    Nat.le_trans (oneWt p.mid) (h p.second),Nat.le_trans (oneWt p.right) (h p.third),
    Nat.le_trans (twoWt p.left p.mid p.xy) a1,Nat.le_trans (twoWt p.left p.right p.xz) b1,
    Nat.le_trans (twoWt p.mid p.right p.yz) c1,
    Nat.le_trans (threeWt p.left p.mid p.right p.xy p.xz p.yz) d1⟩

theorem blank (F H : List Gate) (j : Nat) : Link F H j silent silent silent := by
  refine ⟨fun _ _ => rfl,fun g _ _ => ?_⟩
  split <;> rfl

theorem Triple.valid (r : System F H j T) (s : (goals j).length = 4)
    (p : Triple F H j x y z a b c) :
    fair (sig (goals j) a) (sig (goals j) b) (sig (goals j) c) := by
  have w := p.passTest r s (blank F H j) (n:=0) (Nat.le_of_eq (noCharge _ _ _))
  have e : sig (goals j) silent = 0 := by obtain ⟨_,_,_,_,y⟩ := split4 s;rw [y];simp only [sig,silent];decide
  rw [e] at w;exact w

end
end MC.Cut.Strip.Echo
