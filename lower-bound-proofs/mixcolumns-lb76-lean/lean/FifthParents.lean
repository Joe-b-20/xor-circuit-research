import FifthHoles
import FifthLine
import FifthLedger
namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim
theorem fitsOrSpare (p : Routes.Valid F) (c : Clean F [2,6,7]) (m : x ∈ wires F) (v : Six.quiet x) :
    fits F x ∨ ∃ g ∈ outside F, val g = x := by
  by_cases z : x ∈ primary (col 5)
  · exact .inl (.inl z)
  by_cases w : x &&& stripe 4 = 0
  · exact .inl (.inr (.inl w))
  by_cases u : x ∈ stage F
  · have q := Six.localPure p u 4 (by decide) w
    exact .inl (.inr (.inr ⟨by unfold stripe at *;bv_decide,by unfold hole;rw [q];exact fun j => j u⟩))
  have k : x ∉ inputs := fun e => u ((stageInfo p.fr).1 e)
  obtain ⟨g,t,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right k)
  right
  refine ⟨g,List.mem_filter.mpr ⟨t,?_⟩,rfl⟩
  simp only [Six.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at v
  apply decide_eq_true
  refine ⟨?_,by simp [v.1],by simp [Six.stray,v.2],z⟩
  rintro (d|⟨j,h,f⟩)
  · exact u d
  have q := Physical.inside p (by decide) c t h f
  have off : Lens.window j &&& stripe 4 = 0 := by
    simp at h;rcases h with rfl|rfl|rfl <;> decide
  unfold seeAt at q
  exact w (by bv_decide)

theorem hasGate (p : Routes.Valid F) (m : a ∈ primary (col 5)) : ∃ g ∈ F, val g = a := by
  have a1 := p.ok.2 a (RankEdit.over 5 (by decide) m)
  have z : a ∉ inputs := by
    have b : (primary (col 5)).all (fun x => !inputs.contains x) := by native_decide
    simpa using List.all_eq_true.mp b _ m
  exact List.mem_map.mp ((List.mem_append.mp a1).resolve_right z)

def noise (F : List Gate) (a : Mask) := ∃ x ∈ wires F, Six.quiet x ≠ true ∧
    x &&& stripe 5 ≠ 0 ∧ x &&& stripe 5 = a &&& stripe 5

def useOne (F : List Gate) (a : Mask) := ∃ g ∈ outside F, val g ≠ 0 ∧
    ∃ y, fits F y ∧ stamp F y < stamp F a ∧ a = val g ^^^ y

theorem uniqueOne {G : List Gate} (l : G.length ≤ 1) (s : g ∈ G) (t : h ∈ G) : g = h := by
  apply Classical.byContradiction;intro v
  have : 2 ≤ G.length := subLen (xs:=[g,h]) (by simp [v]) (by simp [s,t])
  omega

theorem alternatives (p : Routes.Valid F) (c : Clean F [2,6,7])
    (l : (outside F).length ≤ 1) (w : fees F ≤ 12) (m : a ∈ primary (col 5)) (h : hole F a) :
    noise F a ∨ useOne F a := by
  obtain ⟨g,t,rfl⟩ := hasGate p m
  obtain ⟨u,v⟩ := Flow.parents p t
  obtain ⟨j,k⟩ := Core.inputsNonzero p.ok.1 p.fr t
  obtain ⟨b,d⟩ := stampEarly p.ok.1 p.fr t
  have tab : (primary (col 5)).all (fun x => Six.quiet x && x &&& stripe 5 != 0) := by native_decide
  obtain ⟨q,n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab _ m)
  have hit := bne_iff_ne.mp n
  have same : Six.quiet g.1 = Six.quiet g.2 := by
    simp only [Six.quiet,Six.act,Six.high,val,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q
    have e1 : g.1 &&& (stripe 0 ||| stripe 3) = g.2 &&& (stripe 0 ||| stripe 3) := by bv_decide
    have e2 : g.1 &&& stripe 7 = g.2 &&& stripe 7 := by bv_decide
    unfold Six.quiet Six.act Six.high;rw [e1,e2]
  by_cases y : Six.quiet g.1 = true
  · right
    rcases fitsOrSpare p c u y with f|⟨i,r,e⟩ <;>
      rcases fitsOrSpare p c v (same ▸ y) with f'|⟨i',r',e'⟩
    · exact (needOne m rfl j k h f f').elim
    · exact ⟨i',r',e'.symm ▸ k,_,f,b,by rw [e',BitVec.xor_comm];rfl⟩
    · exact ⟨i,r,e.symm ▸ j,_,f',d,by rw [e];rfl⟩
    have e2 := uniqueOne l r r'
    subst i'
    exact (hit (by unfold val;bv_decide)).elim
  left
  have z : Six.quiet g.2 ≠ true := fun f => y (same.trans f)
  by_cases s : g.1 &&& stripe 5 = 0
  · exact ⟨g.2,v,z,by unfold val at hit;bv_decide,by unfold val;bv_decide⟩
  by_cases r : g.2 &&& stripe 5 = 0
  · exact ⟨g.1,u,y,s,by unfold val;bv_decide⟩
  have := lineFive p w u y v z s r
  exact (hit (by unfold val;bv_decide)).elim
end
end MC.Cut.Strip.Fold.Triad.Fifth
