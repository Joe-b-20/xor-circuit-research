import FlowShift
namespace MC.Cut.Strip.Flow
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
noncomputable section
open Classical
variable {F G S : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {H : List Gate} {f : Ink}

def transfers (F : List Gate) (f : Ink) (i : Nat) (x : Mask) :=
  dropHigh i && marked F (i-1) x && f i x == f (i-1) x && (f i x &&& stripe i) == 0

def checkTax (F H : List Gate) (f : Ink) (i : Nat) (g : Gate) :=
  f i (val g) != 0 && f i g.1 != 0 && f i g.2 != 0 && !(stage H).contains (f i (val g))
    && !transfers F f i (val g)

def checks (F H : List Gate) (f : Ink) := positions.all fun i =>
  ((stage F).all fun x => ((0:Mask)::stage H).contains (f i x)) &&
  ((primary (col i)).all fun x => f i x == x) &&
  ((box (stage F) i F).all fun x => !(dropHigh i && marked F i x && !(stage F).contains x) ||
    (f i x == f (i-1) x && f i x &&& stripe i == 0)) &&
  (F.all fun g =>
    !(dues F i g && f i (val g) != 0 && !(stage H).contains (f i (val g))
      && !transfers F f i (val g)) ||
    f i (val g) == f i g.1 ^^^ f i g.2)

theorem passCheck (w : tableOK F) (s : i ∈ positions) :
    transfers F f i x = pass F f i x := by
  by_cases a : dropHigh i
  · have z : i=1 ∨ i=4 := by simpa [dropHigh] using a
    have t : i-1 ∈ positions := by rcases z with rfl|rfl <;> decide
    rw [transfers,pass,equalMark w t]
  simp [transfers,pass,a]

theorem good (w : tableOK F) (v : checks F H f) : WithBase F H whole f := by
  have d (i) (s : i ∈ positions) := List.all_eq_true.mp v i s
  simp only [Bool.and_eq_true] at d
  refine ⟨?_,?_,?_,?_⟩
  · intro i s _ x m
    exact List.contains_iff_mem.mp (List.all_eq_true.mp (d i s).1.1.1 x m)
  · intro i s _ x m
    exact beq_iff_eq.mp (List.all_eq_true.mp (d i s).1.1.2 x m)
  · intro i s _ a x m u n
    have y := List.all_eq_true.mp (d i s).1.2 x m
    simpa [a,equalMark w s,u,n] using y
  intro g m i u _ n b c
  obtain ⟨s,u⟩ := List.mem_filter.mp u
  have y := List.all_eq_true.mp (d i s).2 g m
  have t : f i (val g) = 0 ∨ f i (val g) = f i g.1 ^^^ f i g.2 := by
    exact (by simpa [equalDues w s,u,b,passCheck w s,c] using y : f i (val g) = 0#32 ∨ f i (val g) = f i g.1 ^^^ f i g.2)
  exact t.resolve_left n

def observed (F H : List Gate) (f : Ink) :=
  (positions.map fun i => (F.filter fun g => dues F i g && checkTax F H f i g).length).sum

theorem correct (w : tableOK F) :
    kept F + observed F H f + Lens.saving F (tax F H f) = routedCost F := by
  have m : observed F H f = (positions.map fun i =>
      (F.filter fun g => privateAt F i g && tax F H f i g).length).sum := by
    unfold observed
    congr 1;apply List.map_congr_left;intro i s
    simp only [equalDues w s,checkTax,tax,passCheck w s]
  rw [m,←Lens.bill]

theorem realized (w : tableOK F) :
    Bundle.totalCost (build F H f) = kept H + observed F H f := by
  have y := correct (H:=H) (f:=f) w
  rw [Lens.bill F (tax F H f)] at y
  have eq : Bundle.size (build F H f) = fun i =>
      (F.filter fun g => privateAt F i g && tax F H f i g).length := by
    funext i;simp [Bundle.size,build,runInk]
  rw [Bundle.totalCost,eq];change kept H + _ = _
  omega

end
end MC.Cut.Strip.Flow
