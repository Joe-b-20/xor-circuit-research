import MixedCatalog
import MixedFreshDefs
namespace MC.Side.Optimal
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192
private theorem tests : ∀ h ∈ table,
    (∀ z ∈ targets ++ h, closedAt h z = true) ∧
    (∀ a ∈ candidates h, low a ∉ [1,2,4,8]) ∧
    ∀ a ∈ candidates h, ∀ b ∈ candidates h, low a = low b → a = b := by
  have r : validFresh table = true := by native_decide
  intro h m
  obtain ⟨l,g⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp r h m)
  refine ⟨List.all_eq_true.mp l,?_,?_⟩
  · intro a u
    have w := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp g a u)).1
    simpa using w
  · intro a u b v eq
    have t := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp g a u)).2
    have z := List.all_eq_true.mp t b v
    simpa [eq] using z

variable {H h : List Val} {a b z : Val}

private theorem incl (p : H.Perm h) (m : h ∈ table) (k : z ∈ targets ++ h)
    (u : Avoid H z a) : a ∈ availAt h z := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ((tests h m).1 z k)
  induction u with
  | base b _ => exact List.contains_iff_mem.mp (List.all_eq_true.mp l _ b)
  | @step x y _ _ q d hx hy =>
    have w := List.all_eq_true.mp r _ (List.mem_append.mpr (q.imp_right p.mem_iff.mp))
    have t : x ^^^ y ^^^ x = y := by bv_decide
    have g : (availAt h z).any (fun b => (availAt h z).contains (x ^^^ y ^^^ b)) :=
      List.any_eq_true.mpr ⟨_,hx,List.contains_iff_mem.mpr (by rw [t]; exact hy)⟩
    rw [g] at w
    simp only [Bool.or_eq_true,beq_iff_eq,List.contains_iff_mem,Bool.not_true,
      Bool.false_eq_true,or_false] at w
    exact w.resolve_left d

private theorem fresh_in (p : H.Perm h) (m : h ∈ table) (u : Fresh H z) :
    z ∈ candidates h := by
  obtain ⟨a,x,y,rfl,c,d,e,f⟩ := u
  have t := (p.append_left targets).mem_iff.mp a
  have k := incl p m t e
  have l := incl p m t f
  refine List.mem_filter.mpr ⟨t,List.any_eq_true.mpr ⟨x,k,?_⟩⟩
  rw [show x ^^^ y ^^^ x = y by bv_decide]
  simp only [Bool.and_eq_true,bne_iff_ne,List.contains_iff_mem]
  exact ⟨⟨c,d⟩,l⟩

theorem fresh_unique (o : Opt H) (u : Fresh H a) (v : Fresh H b) (eq : low a = low b) :
    a = b := by
  obtain ⟨h,m,p⟩ := o
  exact (tests h m).2.2 a (fresh_in p m u) b (fresh_in p m v) eq

theorem fresh_nonunit (o : Opt H) (u : Fresh H a) : low a ∉ [1,2,4,8] := by
  obtain ⟨h,m,p⟩ := o
  exact (tests h m).2.1 a (fresh_in p m u)

#print axioms fresh_unique
#print axioms fresh_nonunit

end MC.Side.Optimal
