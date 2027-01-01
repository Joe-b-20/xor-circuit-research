import OnlyTwo96
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y : Mask}

/-- Actual column-two output gates where two nonquiet parents cancel. -/
def exits2 (F : List Gate) :=
  F.filter fun g => (primary (col 2)).contains (val g) && !Triple.quiet g.1

theorem quietSame2 (m : val g ∈ primary (col 2)) :
    Triple.quiet g.1 = Triple.quiet g.2 := by
  have tab : (primary (col 2)).all Triple.quiet := by native_decide
  have q := List.all_eq_true.mp tab _ m
  apply Bool.eq_iff_iff.mpr
  simp only [Triple.quiet,act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q ⊢
  unfold val at q;bv_decide

theorem exitOf (k : g ∈ F) (m : val g ∈ primary (col 2)) (n : ¬Triple.quiet g.1) :
    g ∈ exits2 F :=
  List.mem_filter.mpr ⟨k,by simp [m,n]⟩

/-- Each output made by cancellation counts as one unrestricted extra
    mask in the two-stripe computation. -/
theorem exitsPlusBank (p : Valid F) (c : Clean F [5,6,7]) :
    4 ≤ (exits2 F).length + (bank F).length := by
  apply Nat.le_of_not_gt
  intro z
  let H := (exits2 F).map (fun g => image (val g)) ++ bank F
  obtain ⟨u,v,w,d⟩ := pad H (by unfold H; rw [List.length_append,List.length_map];omega)
  apply MC.Gift.exclude u v w (time2 F)
  intro t m
  rw [←show (primary (col 2)).map image = MC.Gift.targets by native_decide] at m
  obtain ⟨a,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,k,rfl⟩ := hasGate p h
  by_cases y : Triple.quiet g.1
  · obtain ⟨l,r⟩ := Flow.parents p k
    obtain ⟨e,f⟩ := stampEarly p.ok.1 p.fr k
    have bb (x) (hx : x ∈ bank F) := d x (List.mem_append.mpr (.inr hx))
    refine ⟨image g.1,image g.2,?_,(readyParent p c h l y e).imp_right (bb _),
      (readyParent p c h r ((quietSame2 h).symm.trans y) f).imp_right (bb _)⟩
    unfold image val;rw [nibXor,nibXor,BitVec.xor_append]
  exact ⟨image (val g),0,by simp,.inr (d _ (List.mem_append.mpr
      (.inl (List.mem_map_of_mem (f:=fun e => image (val e)) (exitOf k h y))))),.inl (.inl (.inl rfl))⟩

theorem exitPressure (p : Valid F) (c : Clean F [5,6,7]) :
    pressure F + 40 + (if Joint.paid F 4 = 0 then 0 else 1) ≤ F.length + (exits2 F).length := by
  have := exitsPlusBank p c
  have := arbitraryClean p c
  omega

theorem exitPressure76 (p : Valid F) (l : F.length ≤ 76) (c : Clean F [5,6,7]) :
    2 + (if Joint.paid F 4 = 0 then 0 else 1) ≤ (exits2 F).length ∧
    (F.filter Triple.live).length + fees F + (if Joint.paid F 4 = 0 then 0 else 1) ≤
      36 + (exits2 F).length := by
  have := exitsPlusBank p c
  have := exitPressure p c
  have := (rankRise p c l).2.1
  unfold LastPressure.pressure at *
  unfold fees
  omega

def light1 (x : Mask) : Prop := x = 0 ∨ x = 0x02 ∨ x = 0x0200 ∨ x = 0x020000 ∨ x = 0x02000000
def light2 (x : Mask) : Prop := x = 0 ∨ x = 0x04 ∨ x = 0x0400 ∨ x = 0x040000 ∨ x = 0x04000000
def pair2 (x : Mask) : Prop := light2 x ∨ x = 0x0404 ∨ x = 0x040004 ∨ x = 0x04000004 ∨
  x = 0x040400 ∨ x = 0x04000400 ∨ x = 0x04040000
private theorem small2 (p : Valid F) (h : x ∈ stage F) (e : x &&& stripe 2 = x) :
    (Joint.paid F 2 = 0 → light2 x) ∧ (Joint.paid F 2 ≤ 1 → pair2 x) := by
  have a : ∀ d : Dict, ∀ y : Nib, MC.Cut.inside y d →
      (MC.Cut.cost d = 0 → y=0 ∨ y=1 ∨ y=2 ∨ y=4 ∨ y=8) ∧
      (MC.Cut.cost d ≤ 1 → y≠7 ∧ y≠11 ∧ y≠13 ∧ y≠14 ∧ y≠15) := by native_decide
  obtain ⟨l,r⟩ := a _ _ (booked 2 h)
  have z := Bundle.entryPrice p.fr (i:=2) (by decide)
  constructor
  · intro q; have t := l (by omega)
    unfold light2;unfold nib at t;unfold stripe at e;bv_decide
  intro q; have t := r (by omega)
  unfold pair2 light2;unfold nib at t;unfold stripe at e;bv_decide

private theorem small1 (p : Valid F) (h : x ∈ stage F) (e : x &&& stripe 1 = x)
    (m : Joint.paid F 1 = 0) : light1 x := by
  have a : ∀ d : Dict, ∀ y : Nib, MC.Cut.inside y d → MC.Cut.cost d = 0 →
      y=0 ∨ y=1 ∨ y=2 ∨ y=4 ∨ y=8 := by native_decide
  have z := Bundle.entryPrice p.fr (i:=1) (by decide)
  have t := a _ _ (booked 1 h) (by omega)
  unfold light1;unfold nib at t;unfold stripe at e;bv_decide

def thin2 (x : Mask) := x = 0x04040602 ∨ x = 0x04060204 ∨ x = 0x06020404 ∨ x = 0x02040406

def permitted2 (F : List Gate) (x : Mask) :=
  thin2 x ∨ (x &&& stripe 1 = 0 ∧ x &&& stripe 2 = 0) ∨
  (x &&& stripe 1 = x ∧ (Joint.paid F 1 = 0 → light1 x)) ∨
  (x &&& stripe 2 = x ∧ (Joint.paid F 2 = 0 → light2 x) ∧ (Joint.paid F 2 ≤ 1 → pair2 x))

theorem quietBound (p : Valid F) (c : Clean F [5,6,7])
    (v : (spare F).length = 0) (h : x ∈ wires F) (q : Triple.quiet x) : permitted2 F x := by
  by_cases m : x ∈ primary (col 2)
  · exact .inl (cases2 m)
  by_cases y : x &&& stripe 1 = 0 ∧ x &&& stripe 2 = 0
  · exact .inr (.inl y)
  have u : x ∈ stage F := by
    by_cases b : x ∈ stage F
    · exact b
    have z : x ∉ inputs := fun s => b ((stageInfo p.fr).1 s)
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp h).resolve_right z)
    -- Track the actual gate, not just its projected value.
    have a : g ∈ spare F := by
      apply List.mem_filter.mpr;refine ⟨k,decide_eq_true ?_⟩
      simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
      refine ⟨?_,by simp [q.1],by simp [Triple.stray,q.2],m⟩
      rintro (j|⟨j,f,d⟩)
      · contradiction
      have t := Physical.inside p (by decide) c k f d
      have t' : Lens.window j &&& stripe 1 = 0 ∧ Lens.window j &&& stripe 2 = 0 := by
        simp at f;rcases f with rfl|rfl|rfl <;> decide
      unfold seeAt at t;bv_decide
    have := List.length_pos_of_mem a;omega
  right;right
  by_cases t : x &&& stripe 1 = 0
  · have a := Six.localPure p u 2 (by decide) (fun e => y ⟨t,e⟩)
    exact .inr ⟨a,small2 p u a⟩
  have a := Six.localPure p u 1 (by decide) t
  exact .inl ⟨a,small1 p u a⟩

theorem forbid2 (a : permitted2 F x) (b : permitted2 F y) (h : thin2 (x ^^^ y))
    (u : x ≠ 0) (v : y ≠ 0) (cap : Joint.paid F 1 + Joint.paid F 2 ≤ 2) : False := by
  unfold permitted2 thin2 pair2 light1 light2 stripe at a b
  unfold thin2 at h
  by_cases e : Joint.paid F 1 = 0 <;> by_cases d : Joint.paid F 2 = 0 <;>
    by_cases z : Joint.paid F 2 ≤ 1 <;> first | omega | (simp [e,d,z] at a b;bv_decide)

theorem fourExits (p : Valid F) (c : Clean F [5,6,7]) (v : (spare F).length = 0)
    (cap : Joint.paid F 1 + Joint.paid F 2 ≤ 2) :
    primary (col 2) ⊆ (exits2 F).map val := by
  intro t m
  obtain ⟨g,k,rfl⟩ := hasGate p m
  obtain ⟨u,w⟩ := Core.inputsNonzero p.ok.1 p.fr k
  obtain ⟨a,b⟩ := Flow.parents p k
  apply List.mem_map_of_mem
  apply exitOf k m
  intro q
  exact forbid2 (quietBound p c v a q) (quietBound p c v b ((quietSame2 m).symm.trans q))
    (cases2 m) u w cap
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
