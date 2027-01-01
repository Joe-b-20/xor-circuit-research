import LowMixed
import QuietOdd
import QuietJoint
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open LowFacts MC.MixedCheck
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
noncomputable section
variable {F G : List Gate} {g d : Gate} {x y z : Mask}

private theorem pool3 (p : Valid F) (s : Plan88 F) (n : (F.filter pure2).length ≤ 3) :
    ∃ a : V, ((F.filter pure2).length ≤ 2 → a = 0) ∧
      ∀ x ∈ wires F, seeAt 2 x = x → code2 x ∈ MC.MixedCheck.seeds ++ (a :: MC.MixedCheck.goals) := by
  have := earlyTwo p s
  have := split2 F
  obtain ⟨d,h⟩ := oneGate (F.filter spill2) (by omega)
  let a := if (F.filter pure2).length ≤ 2 then (0 : V) else code2 (val d)
  refine ⟨a,fun v => if_pos v,?_⟩
  intro x m eq
  by_cases i : code2 x ∈ MC.MixedCheck.seeds
  · exact List.mem_append_left _ i
  apply List.mem_append_right
  by_cases o : x ∈ primary (col 2)
  · exact List.mem_cons_of_mem _ (List.contains_iff_mem.mp
      (List.all_eq_true.mp (show (primary (col 2)).all (fun x => MC.MixedCheck.goals.contains (code2 x))
        by native_decide) _ o))
  have out : x ∉ inputs := fun t => i (List.contains_iff_mem.mp (List.all_eq_true.mp
    (show inputs.all (fun x => MC.MixedCheck.seeds.contains (code2 x)) by native_decide) _ t))
  obtain ⟨g,u,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right out)
  have ne : val g ≠ 0 := fun v => i (by rw [v];decide)
  have b1 : spill2 g := by
    simp [spill2,i,pure2,TwoHoles.aux2,eq,o,Triple.quiet,Triple.act,Triple.high,TwoHoles.in12]
    rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at eq
    unfold stripe at eq ⊢
    bv_decide
  have mem : g ∈ F.filter spill2 := List.mem_filter.mpr ⟨u,b1⟩
  have := List.length_pos_of_mem mem
  exact List.mem_cons.mpr (.inl (by rw [h g mem];exact (if_neg (by omega)).symm))

private theorem off2 (p : Valid F) (s : Plan88 F) (l : (F.filter pure2).length ≤ 2)
    (m : g ∈ F) (v : val g ∈ primary (col 2)) :
    seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2 := by
  obtain ⟨a,e,Q⟩ := pool3 p s (by omega)
  rw [e l] at Q
  have t := of_decide_eq_true (List.all_eq_true.mp (show (primary (col 2)).all (fun t =>
    decide (seeAt 2 t = t ∧ code2 t ∈ MC.MixedCheck.goals)) by native_decide) _ v)
  have n : ¬(seeAt 2 g.1 = g.1 ∧ seeAt 2 g.2 = g.2) := by
    rintro ⟨a,b⟩
    obtain ⟨u,w⟩ := Flow.parents p m
    have h : ∀ x ∈ MC.MixedCheck.seeds ++ (0::MC.MixedCheck.goals), ∀ y ∈ MC.MixedCheck.seeds ++ (0::MC.MixedCheck.goals),
        x ^^^ y ∉ MC.MixedCheck.goals ∨ x = 0 ∨ y = 0 := by native_decide
    have r := h _ (Q _ u a) _ (Q _ w b)
    have c : code2 g.1 ^^^ code2 g.2 = code2 (val g) := by unfold code2 val nib;bv_decide
    have z : code2 g.1 = 0 ∨ code2 g.2 = 0 := r.resolve_left (by rw [c];exact not_not.mpr t.2)
    obtain ⟨l,r⟩ := Core.Trim.stampEarly p.ok.1 p.fr m
    have f : g.1 = val g ∨ g.2 = val g := by
      simp only [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide,stripe,code2,nib,val] at a b z ⊢
      bv_decide
    rcases f with f|f
    · exact Nat.lt_irrefl _ (f ▸ l)
    exact Nat.lt_irrefl _ (f ▸ r)
  have e := t.1
  simp only [seeAt,val] at n e ⊢;bv_decide

theorem twoHasMixed (p : Valid F) (s : Plan88 F) (n : 4 ∉ Exterior.boundary F)
    (l : (F.filter pure2).length ≤ 2) (m : g ∈ F) (v : val g ∈ primary (col 2)) :
    g.1 ∈ (F.filter (mixed F)).map val ∨ g.2 ∈ (F.filter (mixed F)).map val := by
  obtain ⟨a,b⟩ := off2 p s l m v
  obtain ⟨u,w⟩ := Flow.parents p m
  have q := not_or.mp (fun v' => n (Exterior.exit2 p.ok m v v'))
  have t := of_decide_eq_true (List.all_eq_true.mp (show (primary (col 2)).all (fun t =>
    decide (seeAt 2 t ≠ 0)) by native_decide) _ v)
  by_cases e : seeAt 2 g.1 = 0
  · have k : seeAt 2 g.2 ≠ 0 := by unfold seeAt val at *;bv_decide
    exact .inr (List.mem_map.mpr (mixedWire p w (Classical.byContradiction q.2) b k))
  exact .inl (List.mem_map.mpr (mixedWire p u (Classical.byContradiction q.1) a e))

theorem fourMixedLow (p : Valid F) (s : Plan88 F) (n : 4 ∉ Exterior.boundary F)
    (l : (F.filter pure2).length ≤ 2) : 4 ≤ (F.filter (mixed F)).length := by
  let L := (F.filter (mixed F)).map (seeAt 2 ∘ val)
  have one (x : Mask) (a : x ∈ wires F) (q : Triple.quiet x) (b : seeAt 2 x ≠ x) :
      seeAt 2 x ∈ MC.Innovations.sums L := by
    by_cases z : seeAt 2 x = 0
    · rw [z];exact MC.Innovations.zero _
    obtain ⟨g,h,rfl⟩ := mixedWire p a q b z
    exact Quotient.gen (List.mem_map_of_mem h)
  have sub : MC.Innovations.sums (primary (col 2)) ⊆ MC.Innovations.sums L := by
    apply MC.Innovations.included
    intro x h
    obtain ⟨g,m,rfl⟩ := TwoHoles.hasGate p h
    obtain ⟨a,b⟩ := off2 p s l m h
    obtain ⟨u,w⟩ := Flow.parents p m
    have q := not_or.mp (fun v' => n (Exterior.exit2 p.ok m h v'))
    have t := beq_iff_eq.mp (List.all_eq_true.mp (show (primary (col 2)).all (fun t =>
      seeAt 2 t == t) by native_decide) _ h)
    rw [show val g = seeAt 2 g.1 ^^^ seeAt 2 g.2 by unfold seeAt val at t ⊢;bv_decide]
    exact MC.Innovations.add (one _ u (Classical.byContradiction q.1) a)
      (one _ w (Classical.byContradiction q.2) b)
  have k := subLen (show (MC.Innovations.sums (primary (col 2))).Nodup by native_decide) sub
  rw [MC.Innovations.sumsize,MC.Innovations.sumsize,show (primary (col 2)).length = 4 by decide,
    show L.length = (F.filter (mixed F)).length by simp [L]] at k
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp k

theorem threeMixedLow (p : Valid F) (s : Plan88 F) (b : 4 ∉ Exterior.boundary F)
    (n : (F.filter pure2).length ≤ 3) : 3 ≤ (F.filter (mixed F)).length := by
  apply Nat.le_of_not_gt; intro low
  obtain ⟨a,_,P⟩ := pool3 p s n
  obtain ⟨uu,vv,h⟩ := LowFacts.pad ((F.filter (mixed F)).map (code2 ∘ val))
    (by rw [List.length_map];omega)
  obtain ⟨r1,r2,odd⟩ := oddTwo uu vv
  obtain ⟨O,⟨t,m,k⟩,Q⟩ := cert2 a r1 r2
  rw [←show (primary (col 2)).map code2 = MC.MixedCheck.goals by native_decide] at m
  obtain ⟨x,u,rfl⟩ := List.mem_map.mp m
  obtain ⟨g,v,rfl⟩ := TwoHoles.hasGate p u
  have L : seeAt 2 (val g) = val g := beq_iff_eq.mp (List.all_eq_true.mp
    (show (primary (col 2)).all (fun x => seeAt 2 x == x) by native_decide) _ u)
  suffices seeAt 2 (val g) = val g → code2 (val g) ∉ O from this L k
  apply ancestors (P:=fun y => seeAt 2 y = y → code2 y ∉ O) p.ok.1 _ _
    (List.mem_append_left _ (List.mem_map_of_mem v))
  · intro y i _ _ j
    exact (Q _ j).2.2.2.1 (List.contains_iff_mem.mp (List.all_eq_true.mp
      (show inputs.all (fun x => MC.MixedCheck.seeds.contains (code2 x)) by native_decide) _ i))
  intro f i l r E j
  obtain ⟨o,z,z2,w,K⟩ := Q _ j
  have tag : Exterior.tag (val f) = 4 := by
    unfold MC.MixedCheck.odd code2 nib at o
    rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at E
    unfold Exterior.tag stripe
    unfold stripe at E
    simp only [Mask,MC.MixedCheck.V] at E o ⊢
    bv_decide
  have clear := not_or.mp (fun b' => b (tag ▸ Exterior.touch p.ok i b'))
  have nz : val f ≠ 0 := fun eq => w (by rw [eq];decide)
  by_cases eq : seeAt 2 f.1 = f.1 ∧ seeAt 2 f.2 = f.2
  · obtain ⟨x,y⟩ := Flow.parents p i
    exact K _ (P _ x eq.1) _ (P _ y eq.2) (l eq.1) (r eq.2) (by
      unfold code2 val nib
      bv_decide)
  have aux (x : Mask) (a : x ∈ wires F) (c : Triple.quiet x) (ne : seeAt 2 x ≠ x) :
      code2 x = 0 ∨ code2 x = uu ∨ code2 x = vv := by
    by_cases t : seeAt 2 x = 0
    · left
      rw [seeAt,show Lens.window 2 = stripe 1 ||| stripe 2 by decide] at t
      unfold stripe at t;unfold code2 nib;bv_decide
    obtain ⟨g,j,rfl⟩ := mixedWire p a c ne t
    exact .inr (h _ (List.mem_map_of_mem j))
  obtain ⟨t1,t2⟩ := Flow.parents p i
  have left := aux f.1 t1 (Classical.byContradiction clear.1)
    (by simp only [seeAt,val] at eq E ⊢; bv_decide)
  have right := aux f.2 t2 (Classical.byContradiction clear.2)
    (by simp only [seeAt,val] at eq E ⊢; bv_decide)
  have cc : code2 f.1 ^^^ code2 f.2 = code2 (val f) := by unfold val code2 nib;bv_decide
  have res := odd _ _ left right (by rw [cc];exact o)
  rw [cc] at res
  exact res.elim z z2

theorem sixMixedLow (p : Valid F) (s : Plan88 F) (n : 4 ∉ Exterior.boundary F)
    (l : (F.filter pure2).length ≤ 3) :
    6 ≤ (F.filter pure2).length + (F.filter (mixed F)).length := by
  have a := earlyTwo p s
  have b := split2 F
  have c := threeMixedLow p s n l
  by_cases z : (F.filter pure2).length ≤ 2
  · have := fourMixedLow p s n z;omega
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
