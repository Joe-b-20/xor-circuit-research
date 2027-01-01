import PortSum
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2300000
set_option maxRecDepth 6200
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask}

private def usable (g : Gate) := val g != 0
private theorem survives {x : Mask} (m : x ∈ wires F) (u : x ≠ 0) :
    x ∈ wires (F.filter usable) := by
  rcases List.mem_append.mp m with v|v
  · obtain ⟨g,i,rfl⟩ := List.mem_map.mp v
    exact List.mem_append.mpr (.inl (List.mem_map.mpr
      ⟨g,List.mem_filter.mpr ⟨i,bne_iff_ne.mpr u⟩,rfl⟩))
  exact List.mem_append.mpr (.inr v)

private theorem legal (wf : wellFormed F) (fr : Fresh F) : wellFormed (F.filter usable) := by
  induction F with
  | nil => rfl
  | cons g G ih =>
    obtain ⟨a,b⟩ := nz wf fr (List.mem_cons_self (a:=g))
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    rw [List.filter_cons]
    split
    · exact wf_cons.mpr ⟨⟨survives l a,survives r b⟩,ih w fr.2⟩
    exact ih w fr.2

theorem notZero (ok : Run t F) (fr : Fresh F) (l : Least F.length) : (0 : Mask) ∉ wires F := by
  have no : (0 : Mask) ∉ core t := by cases t <;> native_decide
  have r : Run t (F.filter usable) :=
    ⟨legal ok.1 fr, fun _ m => survives (ok.2 m) (fun e => no (e ▸ m))⟩
  have n := l _ _ r
  intro h
  rcases List.mem_append.mp h with q|q
  · obtain ⟨g,i,e⟩ := List.mem_map.mp q
    have u : (F.filter usable).length = F.length :=
      Nat.le_antisymm (List.length_filter_le _ _) n
    have v := List.length_filter_eq_length_iff.mp u _ i
    exact bne_iff_ne.mp v e
  exact no (List.mem_append.mpr (.inl q))

theorem zeroHits (x : Mask) (v : hits positions x = 0) : x = 0 := by
  have o (i : Nat) (u : i < 8) : x &&& stripe i = 0 := by
    have h := List.filter_eq_nil_iff.mp (List.eq_nil_of_length_eq_zero v) _ (List.mem_range.mpr u)
    exact Classical.byContradiction fun a => h (decide_eq_true (show (project i).key x ≠
      (project i).blank from a))
  have p0 := o 0 (by decide)
  have p1 := o 1 (by decide)
  have p2 := o 2 (by decide)
  have p3 := o 3 (by decide)
  have p4 := o 4 (by decide)
  have p5 := o 5 (by decide)
  have p6 := o 6 (by decide)
  have p7 := o 7 (by decide)
  unfold stripe at p0 p1 p2 p3 p4 p5 p6 p7;bv_decide

theorem noUnused (p : Duality t F T U) (least : Least T.length) : unseen U = 0 := by
  unfold unseen
  rw [List.filter_eq_nil_iff.mpr];rfl
  intro z i v
  have q : z = 0 := zeroHits z (beq_iff_eq.mp v)
  exact notZero p.dual p.back least (q ▸ p.inside i)

theorem net (p : Duality t F T U) (least : Least T.length) (eq : U = F.map tag) :
    F.length + sharedCost U = 108 + extraUses t F tag + 2*lostCount t F tag := by
  rw [identity p eq,noUnused p least,Nat.add_zero]
#print axioms MC.Ports.net
end MC.Ports
