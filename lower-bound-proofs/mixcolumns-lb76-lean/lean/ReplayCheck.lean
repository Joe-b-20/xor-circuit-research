import RippleResult
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

/-- Executable reflection of the common edit. The ancestry table has to
pass Lens.tableOK before any execution is used by a theorem. -/
def anyUse (F : List Gate) (v : Mask) :=
  positions.any (fun i => marked F i v)

def cutB (F : List Gate) (g : Gate) (x : Mask) :=
  (stage F).contains x &&
    positions.any (fun i => marked F i (val g) && seeAt i x != x)

def armB (F : List Gate) (ρ : Mask → Mask) (g : Gate) (x : Mask) :=
  if cutB F g x then 0 else ρ x

def savedB (F : List Gate) (ρ : Mask → Mask) (g : Gate) :=
  !(stage F).contains (val g) &&
    (ρ (val g) == 0 || (stage F).contains (ρ (val g)) ||
      armB F ρ g g.1 == 0 || armB F ρ g g.2 == 0 || !anyUse F (val g))

def stockB (F : List Gate) (ρ : Mask → Mask) (i : Nat) :=
  ((wires F).filter (marked F i)).map ρ ++ (0 :: stage F)

def checks (F : List Gate) (ρ : Mask → Mask) :=
  (stage F).all (fun x => ρ x == x) &&
  F.all (fun g => (stage F).contains (val g) ||
    ρ (val g) == (armB F ρ g g.1 ^^^ armB F ρ g g.2))

open Classical

theorem useEq (w : tableOK F) :
    anyUse F x ↔ ∃ i ∈ positions, usedAt F i x := by
  rw [anyUse,List.any_eq_true]
  constructor
  · rintro ⟨i,s,u⟩;rw [equalMark w s] at u;exact ⟨i,s,u⟩
  rintro ⟨i,s,u⟩;exact ⟨i,s,by rw [equalMark w s];exact u⟩

theorem cutEq (w : tableOK F) : cutB F g x ↔ omitArm F g x := by
  simp only [cutB,Bool.and_eq_true,List.contains_iff_mem,List.any_eq_true,bne_iff_ne,
    omitArm,Fits]
  refine and_congr_right fun _ => ⟨?_,?_⟩
  · rintro ⟨i,s,a,b⟩ d
    rw [equalMark w s] at a
    exact b (d i s a)
  intro n
  apply Classical.byContradiction;intro c
  apply n
  intro i s u
  apply Classical.byContradiction
  intro h
  exact c ⟨i,s,by rw [equalMark w s];exact u,h⟩

theorem armEq (w : tableOK F) : armB F ρ g x = arm F ρ g x := by
  simp only [armB,arm,cutEq w]

theorem savedEq (w : tableOK F) : savedB F ρ = removed F ρ := by
  funext g
  apply Bool.eq_iff_iff.mpr
  simp only [savedB,removed,freeEdit,decide_eq_true_eq,Bool.and_eq_true,
    Bool.or_eq_true,Bool.not_eq_true',Bool.eq_false_iff,ne_eq,List.contains_iff_mem,
    beq_iff_eq,armEq w,useEq w,or_assoc]

theorem stockEq (w : tableOK F) (s : i ∈ positions) : stockB F ρ i = stockFor F ρ i := by
  have a : marked F i = usedAt F i := funext (fun _ => equalMark w s)
  rw [stockB,stockFor,a]

theorem readEdit (w : tableOK F) (c : checks F ρ) : Edit F ρ := by
  simp only [checks,Bool.and_eq_true,List.all_eq_true,beq_iff_eq,Bool.or_eq_true,
    List.contains_iff_mem,armEq w] at c
  exact ⟨c.1, fun g m n => (c.2 g m).resolve_left n⟩

theorem sameStock (p : Valid F) (a : Edit F ρ) (b : Edit F τ) (i : Nat) :
    stockFor F ρ i = stockFor F τ i := by
  unfold stockFor
  rw [List.map_congr_left (f:=ρ) (g:=τ) (l:=(wires F).filter (usedAt F i))
    (fun _ m => Edit.unique p a b (List.mem_filter.mp m).1)]

theorem sameSavings (p : Valid F) (a : Edit F ρ) (b : Edit F τ) :
    savings F ρ = savings F τ := by
  apply congrArg List.length
  apply List.filter_congr
  intro g m
  obtain ⟨u,v⟩ := Flow.parents p m
  have w : val g ∈ wires F := tailVal (List.mem_map_of_mem m)
  apply Bool.eq_iff_iff.mpr
  simp only [removed,decide_eq_true_eq,freeEdit,arm,Edit.unique p a b u,
    Edit.unique p a b v,Edit.unique p a b w]

end
end MC.Cut.Strip.Replay
