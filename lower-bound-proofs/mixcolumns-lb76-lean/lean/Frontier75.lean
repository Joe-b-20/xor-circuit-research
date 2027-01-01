import Envelope
import Lower75
namespace MC.Reverse.G75
open MC.Short MC.Sharing
set_option maxHeartbeats 7000000
set_option maxRecDepth 8000
variable {F T gs : List Gate} {e a : Int}

def consistentCounts (s t x r y w : Int) : Bool :=
  let L := 21+s+x-2*r
  let H := 2*x-21-t-r
  let A := max 0 ((s+3*x-96)/2+y)
  let E := max 0 ((t+3*r-96)/2+w)
  decide (x+y ≤ 43 ∧ r+w ≤ 43 ∧ E ≤ y ∧ A ≤ w ∧
      L ≤ H ∧ A-y ≤ H ∧ L ≤ w-E)

def initial : List Six :=
  (spanI 5 11).flatMap fun s => (spanI 6 (17-s)).flatMap fun t =>
  (spanI 23 33).flatMap fun x => (spanI (42+s+t-x) ((194-s-t)/3-x)).flatMap fun r =>
  (spanI 0 (43-x)).flatMap fun y =>
  ((spanI 0 (43-r)).filter (consistentCounts s t x r y)).map fun w => (s,t,x,r,y,w)

def expandOne (p : Six) : List Shape :=
  let (s,t,x,r,y,w) := p
  let Q := (List.range (s.toNat+1)).filter (feasible false s x y)
  let L := (List.range (t.toNat+1)).filter (feasible true t r w)
  Q.flatMap fun q => L.map fun l => (p,q,l)

def survivors : List Shape := initial.flatMap expandOne

theorem before (h : Stable F T e a) (n : F.length = 75) :
    (score false F,score true T,X F,X T,Y F,Y T) ∈ initial ∧
    score false F ≤ 11 ∧ score true T ≤ 12 := by
  have ff := freshLeast h.forward h.minimum
  have mt : Least T.length := h.sameLength.symm ▸ h.minimum
  have ft := freshLeast h.dual mt
  have := helpCount h.forward ff
  have := helpCount h.dual ft
  have := h.sameLength
  have g := h.fPay empty
  have k := h.tPay empty
  have := h.fTagged
  have := h.tTagged
  have := h.fOdd
  have := h.tOdd
  rw [emptyPressure] at g k
  have l : 5 ≤ score false F := scoreBound h.forward ff
  have m : 6 ≤ score true T := scoreBound h.dual ft
  have c : 2*X T-X F+2*score true T+score false F ≤ 55 := by omega
  have v : 2*X F-X T+2*score false F+score true T ≤ 55 := by omega
  have j : 42+score false F+score true T ≤ X F+X T := by omega
  have u : 3*(X F+X T) ≤ 194-score false F-score true T := by omega
  have p : score false F+score true T ≤ 17 := by omega
  refine ⟨?_,by omega,by omega⟩
  refine List.mem_flatMap.mpr ⟨_,inSpan l (by omega),List.mem_flatMap.mpr
    ⟨_,inSpan m (by omega),List.mem_flatMap.mpr ⟨X F,inSpan (by omega) (by omega),
    List.mem_flatMap.mpr ⟨X T,inSpan (by omega) (by omega),List.mem_flatMap.mpr
    ⟨Y F,inSpan (by omega) (by omega),List.mem_map.mpr ⟨Y T,List.mem_filter.mpr
    ⟨inSpan (by omega) (by omega),?_⟩,rfl⟩⟩⟩⟩⟩⟩
  unfold consistentCounts
  dsimp only
  apply decide_eq_true
  omega

theorem contained (h : Stable F T e a) (n : F.length = 75) : shape F T ∈ survivors := by
  obtain ⟨m,l,k⟩ := before h n
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have := (labelCounts h.forward.1 ff false).2
  have := (labelCounts h.dual.1 ft true).2
  have : 0 ≤ HH false F := by unfold HH;omega
  have : 0 ≤ HH true T := by unfold HH;omega
  refine List.mem_flatMap.mpr ⟨_,m,List.mem_flatMap.mpr
    ⟨(absent false F).length,List.mem_filter.mpr ⟨List.mem_range.mpr ?_,
      within h.forward ff n (by omega)⟩,List.mem_map.mpr ⟨(absent true T).length,
      List.mem_filter.mpr ⟨List.mem_range.mpr ?_,within h.dual ft (h.sameLength.trans n) (by omega)⟩,
      rfl⟩⟩⟩
  · change _ < (score false F).toNat+1;omega
  change _ < (score true T).toNat+1;omega

def splitCount := (initial.map fun p => (p.1.toNat+1)*(p.2.1.toNat+1)).sum

def inBox : Shape → Bool
  | ((s,t,x,r,y,w),q,l) => decide (5 ≤ s ∧ s ≤ 10 ∧ 6 ≤ t ∧ t ≤ 8 ∧
      24 ≤ x ∧ x ≤ 30 ∧ 26 ≤ r ∧ r ≤ 30 ∧ y ≤ 11 ∧ w ≤ 6 ∧ q ≤ 10 ∧ l ≤ 8)

theorem totals : initial.length = 22384 ∧ splitCount = 1190167 ∧
    survivors.length = 9952 ∧ survivors.all inBox = true := by native_decide

theorem retained {F T : List Gate} (i : shape F T ∈ survivors) :
    24 ≤ X F ∧ X F ≤ 30 ∧ 26 ≤ X T ∧ X T ≤ 30 ∧ Y F ≤ 11 ∧ Y T ≤ 6 := by
  have a := List.all_eq_true.mp totals.2.2.2 _ i
  simp only [shape,inBox,decide_eq_true_eq] at a
  omega

theorem reduction (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ survivors ∧
      24 ≤ X F ∧ X F ≤ 30 ∧ 26 ≤ X T ∧ X T ≤ 30 ∧ Y F ≤ 11 ∧ Y T ≤ 6 := by
  obtain ⟨F,T,e,a,h,l⟩ := simultaneous hc
  have cf : Computes F := ⟨h.forward.1,fun _ m => h.forward.2 (List.mem_append.mpr (.inr m))⟩
  have := unrestricted75 cf
  have eq : F.length = 75 := by omega
  have i := contained h eq
  exact ⟨F,T,e,a,h,eq,i,retained i⟩

#print axioms MC.Reverse.G75.totals
#print axioms MC.Reverse.G75.reduction
end MC.Reverse.G75
