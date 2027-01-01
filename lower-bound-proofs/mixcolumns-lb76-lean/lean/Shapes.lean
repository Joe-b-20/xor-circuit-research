import Incidences
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3500000
set_option maxRecDepth 7000
variable {F T gs : List Gate} {t : Bool} {e a : Int}

theorem emptyPressure (t : Bool) (L : List Gate) : pressure t empty L = 0 := by
  have z (x : Mask) : flag t empty x = 0 := by simp [flag,counted,empty]
  have s (A : Board) : fBank t empty A = 0 := by
    induction A with
    | nil => rfl
    | cons w A ih => cases w; rw [fBank_cons,z,ih];rfl
  have r : press t empty L = 0 := by
    induction L with
    | nil => rfl
    | cons g L ih => rw [press_cons,excess,z,z,z,ih];rfl
  rw [pressure,r,s,s];rfl

structure Limits (s t x r y w e a : Int) : Prop where
  sLow : 5 ≤ s
  tLow : 6 ≤ t
  yLow : 0 ≤ e ∧ e ≤ y
  wLow : 0 ≤ a ∧ a ≤ w
  sizeF : x+y ≤ 42
  sizeT : r+w ≤ 42
  tagF : s+3*x-94+2*y ≤ 2*a
  tagT : t+3*r-94+2*w ≤ 2*e
  left : 22+s+x-2*r ≤ a-e
  right : 22+t+r-2*x ≤ e-a

theorem Stable.constraints (h : Stable F T e a) (n : F.length = 74) :
    Limits (score false F) (score true T) (X F) (X T) (Y F) (Y T) e a := by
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
  rw [emptyPressure] at g k
  exact ⟨scoreBound h.forward ff,scoreBound h.dual ft,h.fOdd,h.tOdd,
    by omega,by omega,by omega,by omega,by omega,by omega⟩

theorem budget87 (hc : Computes gs) (n : gs.length ≤ 87) :
    ∃ F T e a, Stable F T e a ∧ F.length ≤ 87 ∧
      ∀ f g, 18 + tally F T + pressure false f F + pressure true g T ≤ X F + X T ∧
        3*(X F + X T) + tally F T ≤ 266 ∧
        4*tally F T + 3*(pressure false f F + pressure true g T) ≤ 212 := by
  obtain ⟨F,T,e,a,h,l⟩ := simultaneous hc
  refine ⟨F,T,e,a,h,by omega,?_⟩
  intro f g
  have := h.fPay f
  have := h.tPay g
  have := h.fCap
  have := h.tCap
  unfold tally
  omega

theorem corner {s t x r y w e a : Int} (h : Limits s t x r y w e a) :
    (x ≤ 21+s → t = 6 ∧ r = 29 ∧ x = 21+s) ∧ s ≤ 7 ∧ t ≤ 8 := by
  cases h
  have c : 2*r-x+2*t+s ≤ 50 := by omega
  have d : 2*x-r+2*s+t ≤ 50 := by omega
  have l : 44+s+t ≤ x+r := by omega
  have k : s+t ≤ 14 := by omega
  have u : s+t = 14 → x = 29 ∧ r = 29 ∧ s = 7 ∧ t = 7 := by
    intro tight
    have j : x+r = 58 := by omega
    have b : s+3*x-94+2*y = 2*w := by omega
    have f : t+3*r-94+2*w = 2*y := by omega
    have g : 22+s+x-2*r = w-y := by omega
    omega
  by_cases v : s+t = 14
  · obtain ⟨_,_,_,_⟩ := u v;omega
  omega

abbrev Six := Int × Int × Int × Int × Int × Int
abbrev Shape := Six × Nat × Nat

def spanI (lo hi : Int) := (List.range (hi-lo+1).toNat).map fun (i : Nat) => lo+(i:Int)

theorem inSpan {lo hi v : Int} (l : lo ≤ v) (u : v ≤ hi) : v ∈ spanI lo hi :=
  List.mem_map.mpr ⟨(v-lo).toNat,List.mem_range.mpr (by omega),by omega⟩

def viable (s t x r y w : Int) : Bool :=
  let L := 22+s+x-2*r
  let H := 2*x-22-t-r
  let A := max 0 ((s+3*x-93)/2+y)
  let E := max 0 ((t+3*r-93)/2+w)
  decide (x+y ≤ 42 ∧ r+w ≤ 42 ∧ E ≤ y ∧ A ≤ w ∧
      L ≤ H ∧ A-y ≤ H ∧ L ≤ w-E)

def primaryCounts : List Six :=
  (spanI 5 7).flatMap fun s => (spanI 6 8).flatMap fun t =>
  (spanI 24 33).flatMap fun x => (spanI 24 33).flatMap fun r =>
  (spanI 0 18).flatMap fun y =>
  ((spanI 0 18).filter (viable s t x r y)).map fun w => (s,t,x,r,y,w)

theorem includedCounts {s t x r y w : Int} (h : Limits s t x r y w e a) :
    (s,t,x,r,y,w) ∈ primaryCounts := by
  have ⟨_,_,_⟩ := corner h
  cases h
  have c : 2*r-x+2*t+s ≤ 50 := by omega
  have d : 2*x-r+2*s+t ≤ 50 := by omega
  have l : 44+s+t ≤ x+r := by omega
  refine List.mem_flatMap.mpr ⟨s,inSpan (by omega) (by omega),List.mem_flatMap.mpr
    ⟨t,inSpan (by omega) (by omega),List.mem_flatMap.mpr ⟨x,inSpan (by omega) (by omega),
    List.mem_flatMap.mpr ⟨r,inSpan (by omega) (by omega),List.mem_flatMap.mpr
    ⟨y,inSpan (by omega) (by omega),List.mem_map.mpr ⟨w,List.mem_filter.mpr
    ⟨inSpan (by omega) (by omega),?_⟩,rfl⟩⟩⟩⟩⟩⟩
  unfold viable
  dsimp only
  apply decide_eq_true
  omega

def rawCounts : List Shape := primaryCounts.flatMap fun p =>
  (List.range (p.1.toNat+1)).flatMap fun q =>
  (List.range (p.2.1.toNat+1)).map fun l => (p,q,l)

def possible (s x y : Int) (q : Nat) :=
  let h := 42-x-y
  let b := y+s-q
  let p : Int := ↑(q*(q-1))
  decide (64 ≤ 4*h+2*b+p ∧ 128 ≤ 10*h+4*b+p ∧ 192 ≤ 18*h+6*b+p)

def shortList := rawCounts.filter fun ((s,t,x,r,y,w),q,l) =>
  possible s x y q && possible t r w l

def shape (F T : List Gate) : Shape :=
  ((score false F,score true T,X F,X T,Y F,Y T),(absent false F).length,(absent true T).length)

theorem stage (ok : Run t gs) (fr : Fresh gs) (n : gs.length = 74) :
    ((absent t gs).length : Int) ≤ score t gs ∧
    possible (score t gs) (X gs) (Y gs) (absent t gs).length = true := by
  have b := (labelCounts ok.1 fr t).2
  have z : 0 ≤ HH t gs := by unfold HH;omega
  have a := incidence ok fr
  have c := helpCount ok fr
  dsimp only at a
  refine ⟨by omega,?_⟩
  unfold possible
  dsimp only
  apply decide_eq_true
  omega

theorem Stable.enclosed (h : Stable F T e a) (n : F.length = 74) : shape F T ∈ shortList := by
  obtain ⟨l,b⟩ := stage h.forward (freshLeast h.forward h.minimum) n
  obtain ⟨m,c⟩ := stage h.dual (freshLeast h.dual (h.sameLength.symm ▸ h.minimum)) (h.sameLength.trans n)
  refine List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨_,includedCounts (h.constraints n),
    List.mem_flatMap.mpr ⟨(absent false F).length,List.mem_range.mpr ?_,
      List.mem_map.mpr ⟨(absent true T).length,List.mem_range.mpr ?_,rfl⟩⟩⟩,?_⟩
  · change _ < (score false F).toNat+1;omega
  · change _ < (score true T).toNat+1;omega
  exact Bool.and_eq_true _ _ |>.mpr ⟨b,c⟩

theorem census : primaryCounts.length = 1720 ∧ rawCounts.length = 79715 ∧
    shortList.length = 5515 ∧ shortList.all (fun ((_,_,x,r,y,w),_,_) =>
      decide (26 ≤ x ∧ x ≤ 31 ∧ 26 ≤ r ∧ r ≤ 30 ∧ y ≤ 8 ∧ w ≤ 8 ∧ x+y ≤ 36 ∧ r+w ≤ 36)) = true := by
  native_decide

theorem reduction74 (hc : Computes gs) (n : gs.length ≤ 74) :
    ∃ F T e a, Stable F T e a ∧ F.length = 74 ∧ shape F T ∈ shortList := by
  obtain ⟨F,T,e,a,h,l⟩ := simultaneous hc
  have := bound74 h.forward
  exact ⟨F,T,e,a,h,by omega,h.enclosed (by omega)⟩

#print axioms MC.Reverse.budget87
#print axioms MC.Reverse.census
#print axioms MC.Reverse.reduction74
end MC.Reverse
