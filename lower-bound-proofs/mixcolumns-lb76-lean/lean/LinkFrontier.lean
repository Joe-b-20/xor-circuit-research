import LinkCost
namespace MC.Lane
open MC.Short MC.Sharing MC.Reverse MC.Reverse.G75
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000

def joint : Shape → Bool
  | ((s,t,x,r,y,w),q,l) => !(options false s x y q).isEmpty && !(options true t r w l).isEmpty

def linked := reduced.filter joint
def layer (k : Int) := linked.filter fun z => decide (slack z = k)
def side (f b : Bool) := (layer 1).filter fun z =>
  Matching.possible 1 z == f && Matching.possible 0 z == b

def fixed : Shape → Bool
  | ((s,t,x,r,y,w),q,l) => decide (s = 8 ∧ x = 29 ∧ q = 8 ∧ y ≤ 2 ∧
      ((t = 6 ∧ r = 28 ∧ l = 6 ∧ w = 2) ∨ (t = 7 ∧ r = 29 ∧ 6 ≤ l ∧ l ≤ 7) ∨
        (t = 8 ∧ r = 30 ∧ 6 ≤ l ∧ l ≤ 8)))

theorem sizes : linked.length = 345 ∧ (layer 0).length = 330 ∧ (layer 1).length = 15 ∧
    (side true false).length = 4 ∧ (side false true).length = 5 ∧
    (side true true).length = 6 ∧ (layer 1).all fixed = true := by native_decide

variable {F T gs : List Gate} {e a : Int}

theorem actual (h : Stable F T e a) (n : F.length = 75) :
    (loaded false F).length ∈ options false (score false F) (X F) (Y F) (absent false F).length ∧
    (loaded true T).length ∈ options true (score true T) (X T) (Y T) (absent true T).length := by
  obtain ⟨_,l,k⟩ := before h n
  have ff := freshLeast h.forward h.minimum
  have ft := freshLeast h.dual (h.sameLength.symm ▸ h.minimum)
  have z := (PrivateHelper.low h n).1
  have p := paid h n
  have := (labelCounts h.forward.1 ff false).2
  have := (labelCounts h.dual.1 ft true).2
  have : 0 ≤ HH false F := by unfold HH;omega
  have : 0 ≤ HH true T := by unfold HH;omega
  exact ⟨charge h.forward ff n (by omega) (by omega),
    charge h.dual ft (h.sameLength.trans n) (by omega) (by omega)⟩

theorem narrow (h : Stable F T e a) (n : F.length = 75) : shape F T ∈ linked := by
  obtain ⟨f,b⟩ := actual h n
  refine List.mem_filter.mpr ⟨necessary h n,?_⟩
  simp only [joint,shape,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff]
  exact ⟨fun e => List.ne_nil_of_mem f (List.isEmpty_iff.mp e),fun e => List.ne_nil_of_mem b (List.isEmpty_iff.mp e)⟩

/-- All failed improvements to the upper bound are quantified over arbitrary
unrestricted programs. The extra restrictions depend on the shortest size. -/
theorem below88 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Stable F T e a ∧ 75 ≤ F.length ∧ F.length ≤ gs.length ∧
      (Matching.singles false F).length + (Matching.singles true T).length = 64 ∧
      Matching.Separated false F ∧ Matching.Separated true T ∧
      (F.length = 75 → shape F T ∈ linked ∧ Matching.Matched F T ∧
        Matching.possible (overflowAt false F) (shape F T) = true) := by
  obtain ⟨F,T,e,a,h,l,b,_,_,s,u,v,_⟩ := Matching.below88 hc n
  exact ⟨F,T,e,a,h,l,b,s,u,v,fun i => ⟨narrow h i,Matching.classification h i,Matching.necessary h i⟩⟩

theorem linked75 (hc : Computes gs) (n : gs.length ≤ 75) :
    ∃ F T e a, Stable F T e a ∧ F.length = 75 ∧ shape F T ∈ linked ∧
      Matching.Matched F T ∧ Matching.possible (overflowAt false F) (shape F T) = true := by
  obtain ⟨F,T,e,a,h,l,b,_,_,_,u⟩ := below88 hc (by omega)
  have z : F.length = 75 := by omega
  exact ⟨F,T,e,a,h,z,u z⟩

#print axioms MC.Lane.linked75
#print axioms MC.Lane.below88
#print axioms MC.Lane.sizes
end MC.Lane
