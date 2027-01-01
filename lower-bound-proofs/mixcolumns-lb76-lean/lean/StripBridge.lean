import StripMeasure
import CutFrontier
namespace MC.Cut.Strip
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 2800000
set_option maxRecDepth 7500
variable {F T : List Gate} {U : Word} {tag : Gate → Mask} {g : Gate} {i j : Nat}

theorem pairCapture (p : Duality false F T U) (eq : U = F.map tag)
    (n : lostCount false F tag = 0) (m : g ∈ F) (o : val g ∉ stage F)
    (a : i ∈ support (tag g)) (b : j ∈ support (tag g))
    (d : i = 0 ∧ j = 1 ∨ i = 3 ∧ j = 4) : skip (stage F) F tag j g := by
  obtain ⟨s,t⟩ := visible a
  obtain ⟨u,v⟩ := visible b
  have r : dropHigh j ∧ ((starts false (MC.Cut.paired i j)).all
      fun x => (x &&& ~~~(paidMask j)) == x) := by
    rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> native_decide
  have gr : Growing (MC.Cut.paired i j) := by
    intro z f l h
    obtain ⟨e,y⟩ := Bool.and_eq_true_iff.mp h
    exact Bool.and_eq_true_iff.mpr ⟨l i (List.mem_range.mp s) e,l j (List.mem_range.mp u) y⟩
  have run := wideRun p eq gr
  rw [show canceled false F tag = [] from List.eq_nil_of_length_eq_zero
    (by rw [canceledLength,n]),List.append_nil] at run
  have raw : starts false (MC.Cut.paired i j) ⊆ inputs := by
    rw [← (endpoints false).2.2.1];exact (List.filter_sublist.map Prod.fst).subset
  have l := captured p.ok.1 p.fr r.1 run List.filter_sublist.subset raw
    (fun _ h => beq_iff_eq.mp (List.all_eq_true.mp r.2 _ h))
  have k : val g ∈ box (stage F) j F := l (List.mem_append.mpr (.inl (List.mem_map.mpr
    ⟨g,List.mem_filter.mpr ⟨m,Bool.and_eq_true_iff.mpr ⟨t,v⟩⟩,rfl⟩)))
  exact Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨by simpa using o,
    (List.mem_filter.mp b).2⟩,List.contains_iff_mem.mpr k⟩

theorem bridgeRefund (p : Duality false F T U) (eq : U = F.map tag)
    (n : lostCount false F tag = 0) :
    spill (stage F) F tag ≤ avoided F tag 1 + avoided F tag 4 := by
  obtain ⟨size,shape⟩ := bridgeCount p eq n
  rw [size,avoided,avoided,← List.length_append]
  apply subLen (((gatesND p.fr).filter _).filter _)
  intro g m
  obtain ⟨i,j,h,d⟩ := shape _ m
  obtain ⟨u,v⟩ := List.mem_filter.mp (List.mem_filter.mp m).1
  have c {k l : Nat} := pairCapture (i:=k) (j:=l) p eq n u (by simpa using v)
  have a : i ∈ support (tag g) := by rw [h];simp
  have b : j ∈ support (tag g) := by rw [h];simp
  simp [rect] at d
  apply List.mem_append.mpr
  rcases d with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact .inl (List.mem_filter.mpr ⟨u,c a b (by decide)⟩)
  · exact .inl (List.mem_filter.mpr ⟨u,c b a (by decide)⟩)
  · exact .inr (List.mem_filter.mpr ⟨u,c a b (by decide)⟩)
  · exact .inr (List.mem_filter.mpr ⟨u,c b a (by decide)⟩)

theorem separatedCredit (F : List Gate) (tag : Gate → Mask) :
    avoided F tag 1 + avoided F tag 4 ≤ credit F tag := by
  unfold credit rebate
  rw [show positions = [0,1,2,3,4,5,6,7] by decide]
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil];omega

theorem clean83 (p : Duality false F T U) (eq : U = F.map tag)
    (n : lostCount false F tag = 0) : 83 + unused F ≤ F.length := by
  have a := bridgeRefund p eq n
  have b := mixed83 p eq
  have c := separatedCredit F tag
  omega
#print axioms MC.Cut.Strip.clean83
end MC.Cut.Strip
