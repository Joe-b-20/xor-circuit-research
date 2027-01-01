import SecondHoles
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim TwoGap Triple LastPressure
def spare (F : List Gate) := F.filter (spareGate F [5,6,7] 2)
def fees (F : List Gate) := (F.filter (fun g => feed g || stray g)).length
theorem fitsOrSpare (p : Routes.Valid F) (c : Clean F [5,6,7]) (m : x ∈ wires F) (v : Triple.quiet x) :
    fits F x ∨ ∃ g ∈ spare F, val g = x := by
  by_cases z : x ∈ primary (col 2)
  · exact .inl (.inl z)
  by_cases w : x &&& stripe 1 = 0
  · exact .inl (.inr (.inl w))
  by_cases u : x ∈ stage F
  · have q := Six.localPure p u 1 (by decide) w
    exact .inl (.inr (.inr ⟨by unfold stripe at *;bv_decide,by unfold hole;rw [q];exact fun j => j u⟩))
  have k : x ∉ inputs := fun e => u ((stageInfo p.fr).1 e)
  obtain ⟨g,t,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right k)
  right
  refine ⟨g,List.mem_filter.mpr ⟨t,?_⟩,rfl⟩
  simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at v
  apply decide_eq_true
  refine ⟨?_,by simp [v.1],by simp [Triple.stray,v.2],z⟩
  rintro (d|⟨j,h,f⟩)
  · exact u d
  have q := Physical.inside p (by decide) c t h f
  have off : Lens.window j &&& stripe 1 = 0 := by
    simp at h;rcases h with rfl|rfl|rfl <;> decide
  unfold seeAt at q
  exact w (by bv_decide)

theorem hasGate (p : Routes.Valid F) (m : a ∈ primary (col 2)) : ∃ g ∈ F, val g = a := by
  have a1 := p.ok.2 a (RankEdit.over 2 (by decide) m)
  have z : a ∉ inputs := by
    have b : (primary (col 2)).all (fun x => !inputs.contains x) := by native_decide
    simpa using List.all_eq_true.mp b _ m
  exact List.mem_map.mp ((List.mem_append.mp a1).resolve_right z)

def useOne (F : List Gate) (a : Mask) := ∃ g ∈ spare F, val g ≠ 0 ∧
    ∃ y, fits F y ∧ stamp F y < stamp F a ∧ a = val g ^^^ y

theorem uniqueOne {G : List Gate} (l : G.length ≤ 1) (s : g ∈ G) (t : h ∈ G) : g = h := by
  apply Classical.byContradiction;intro v
  have : 2 ≤ G.length := subLen (xs:=[g,h]) (by simp [v]) (by simp [s,t])
  omega

theorem alternatives (p : Routes.Valid F) (c : Clean F [5,6,7])
    (l : (spare F).length ≤ 1) (w : fees F ≤ 11) (m : a ∈ primary (col 2)) (h : hole F a) :
    useOne F a := by
  obtain ⟨g,t,rfl⟩ := hasGate p m
  obtain ⟨u,v⟩ := Flow.parents p t
  obtain ⟨j,k⟩ := Core.inputsNonzero p.ok.1 p.fr t
  obtain ⟨b,d⟩ := stampEarly p.ok.1 p.fr t
  have tab : (primary (col 2)).all (fun x => Triple.quiet x && x &&& stripe 2 != 0) := by native_decide
  obtain ⟨q,n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab _ m)
  have hit := bne_iff_ne.mp n
  have same : Triple.quiet g.1 = Triple.quiet g.2 := by
    simp only [Triple.quiet,Triple.act,Triple.high,val,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q
    have e1 : g.1 &&& (stripe 0 ||| stripe 3) = g.2 &&& (stripe 0 ||| stripe 3) := by bv_decide
    have e2 : g.1 &&& stripe 7 = g.2 &&& stripe 7 := by bv_decide
    unfold Triple.quiet Triple.act Triple.high;rw [e1,e2]
  by_cases y : Triple.quiet g.1 = true
  · rcases fitsOrSpare p c u y with f|⟨i,r,e⟩ <;>
      rcases fitsOrSpare p c v (same ▸ y) with f'|⟨i',r',e'⟩
    · exact (needOne m rfl j k h f f').elim
    · exact ⟨i',r',e'.symm ▸ k,_,f,b,by rw [e',BitVec.xor_comm];rfl⟩
    · exact ⟨i,r,e.symm ▸ j,_,f',d,by rw [e];rfl⟩
    have e2 := uniqueOne l r r'
    subst i'
    exact (hit (by unfold val;bv_decide)).elim
  have z : Triple.quiet g.2 ≠ true := fun f => y (same.trans f)
  have nz : (primary (col 2)).all (fun x => tau x != 0) := by native_decide
  have a := bne_iff_ne.mp (List.all_eq_true.mp nz _ m)
  apply False.elim;apply a
  rw [val,tauXor,evenTwo p w u y,evenTwo p w v z]; rfl

theorem noSingleSpare (p : Routes.Valid F) (c : Clean F [5,6,7]) (l : (spare F).length ≤ 1)
    (w : fees F ≤ 11) (v : Joint.paid F 1 ≤ 2) : False := by
  obtain ⟨a,ma,b,mb,ne,ha,hb,hd⟩ := twoHoles p v
  obtain ⟨g,i,r,y,d,f,e⟩ := alternatives p c l w ma ha
  obtain ⟨j,k,_,x,q,t',e'⟩ := alternatives p c l w mb hb
  have eq := uniqueOne l i k
  subst j
  by_cases m : y = b
  · rw [m] at f
    have ex : x ≠ a := by intro eq;rw [eq] at t';omega
    have hd' : hole F (b ^^^ a) := by rw [BitVec.xor_comm];exact hd
    exact twoUse mb ma (Ne.symm ne) e' e ex r hd' q d
  exact twoUse ma mb ne e e' m r hd d q
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
