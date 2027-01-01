import BalanceCuts
namespace MC.Cut.Strip.Fold.Triad
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h k : Gate} {X Y Z : Mask} {ρ : Mask → Mask}
variable {i j t r : Nat} {a d : Spot} {x y : Mask} {I : Word}
variable {s u : Nat} {P Q : Bundle.Plan} {L : List Nat} {n : Nat}


def Supplied (F : List Gate) := ∀ i, i = 1 ∨ i = 2 → Useful (stage F) i

theorem supplyAt88 (p : Valid F) (v : Bundle.Valid P) (e : P.root = F)
    (k : Bundle.totalCost P ≤ 88) : Supplied F := by
  intro i u
  apply Classical.byContradiction;intro neg
  have s : i ∈ positions := by rcases u with rfl|rfl <;> decide
  have z : Bundle.W P i = 0 := by
    rw [Bundle.W,e];exact Bridge.missing p s neg
  have y := (Bundle.Stage.gainBound v s).2.2.2.mpr (.inr z)
  rcases u with rfl|rfl
  · have := (Bundle.Stage.paidGains v k).1;omega
  have := (Bundle.Stage.secondGain v k).1;omega

namespace ReaderCount

theorem buyList (b : Build [] P)
    (l : ∀ x ∈ I, localTo 1 x ∨ localTo 2 x)
    (t : ∀ i, i = 1 ∨ i = 2 → stripe i ∈ I → Useful (top P) i) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ I ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 2 * I.length := by
  induction I generalizing P with
  | nil => exact ⟨P,b,List.Subset.refl _,List.nil_subset _,by simp⟩
  | cons x I ih =>
    obtain ⟨i,a,y⟩ : ∃ i, (i=1 ∨ i=2) ∧ localTo i x := by
      rcases l _ List.mem_cons_self with r|r
      · exact ⟨1,.inl rfl,r⟩
      exact ⟨2,.inr rfl,r⟩
    have s : i ∈ positions := by rcases a with rfl|rfl <;> decide
    obtain ⟨T,h,c,m,j⟩ := Bridge.cheap b s y (fun e => t i a (e ▸ List.mem_cons_self))
    have d (i) (w : i=1 ∨ i=2) (u : stripe i ∈ I) : Useful (top T) i := by
      obtain ⟨z,v,r⟩ := t i w (List.mem_cons_of_mem _ u)
      exact ⟨z,c v,r⟩
    obtain ⟨Q,f,g,v,k⟩ := ih h (fun _ m => l _ (List.mem_cons_of_mem _ m)) d
    exact ⟨Q,f,c.trans g,List.cons_subset.mpr ⟨g m,v⟩,by rw [List.length_cons];omega⟩

theorem priceFour (rich : Supplied F) (q : Drop.Batch F L ρ n) (b : Build [] P)
    (img : Images F P ρ) (num : I.length ≤ 2)
    (l : ∀ x ∈ I.map ρ, localTo 1 x ∨ localTo 2 x) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ I.map ρ ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + 4 := by
  have t (i) (d : i = 1 ∨ i = 2) (h : stripe i ∈ I.map ρ) : Useful (top P) i := by
    obtain ⟨y,m,v,z⟩ := rich i d
    have s : i ∈ positions := by rcases d with rfl|rfl <;> decide
    by_cases j : i ∈ L
    · have t : i + 1 ∈ positions := by rcases d with rfl|rfl <;> decide
      obtain ⟨x,_,e⟩ := List.mem_map.mp h
      have see (x) : seeAt i (seeAt (i+1) x) = x &&& stripe i := by
        have a : Lens.window i &&& Lens.window (i+1) = stripe i := by
          rcases d with rfl|rfl <;> decide
        unfold seeAt;bv_decide
      apply (q.noFullOn _ s j (x &&& stripe i) (by unfold localTo;bv_decide) ?_).elim
      rw [←see,←q.lin.comm _ s,←q.lin.comm _ t,see,e];bv_decide
    have z1 := img _ m
    rw [q.outside _ s j _ v] at z1
    exact ⟨y,z1,v,z⟩
  
  obtain ⟨Q,u,v,w,e⟩ := buyList b l t
  exact ⟨Q,u,v,w,by rw [List.length_map] at e;omega⟩

def cap4 (r : Nat) := if r = 2 then 4 else 3

theorem DualSide.buyFour (a : DualSide F r s X Y ρ)
    (rich : Supplied F) (q : Drop.Batch F L ρ n) (b : Build [] P) (img : Images F P ρ) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ (targets F r 7).map ρ ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + cap4 r := by
  have num := a.q.count a.nf
  rw [a.bx.count] at num
  by_cases e : r = 2
  · rw [cap4,if_pos e]
    exact priceFour rich q b img num (fun _ m => (a.region m).1 e)
  rw [cap4,if_neg e]
  apply keepBoth b (by simpa using num)
  obtain ⟨d,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F r).length by
    rw [a.bx.count];decide)
  have c := (only7 a.q (List.mem_filter.mp (arrival.mp m).2.1).1 (arrival.mp m).2.2.1).2
  rcases c.resolve_left e with y|y
  · exact ⟨4,by decide,fun _ m => (a.region m).2.1 y⟩
  exact ⟨6,by decide,fun _ m => (a.region m).2.2 y⟩

end ReaderCount
theorem twoSevenFour (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (bx : Fold.Band F r 7 X) (byy : Fold.Band F s 7 Y) (rs : r ≠ s)
    (nf : ¬Forked F r) (ng : ¬Forked F s) (rich : Supplied F)
    (us : u ∈ positions) (un : u ≠ 7) (lz : localTo u Z)
    (away : ∀ j, j ≠ r → j ≠ s → ∀ a ∈ arrivals F j, Portals.signal F a = Z)
    (rz : TwoReaders F Z) : Charge F 10 := by
  have fz := ind.2.2.1
  obtain ⟨ρ,q,z,_⟩ := (Drop.batchNil p).addOne p us un (by simp) lz
    (RankEdit.Pair.present p fz) fz.1
  have far := q.outside 7 bx.pos (by simp [Ne.symm un])
  have left := ReaderCount.bandDistrict p bx
  have right := ReaderCount.bandDistrict p byy
  have same (j) (a : j ≠ r) (b : j ≠ s) (c) (m : c ∈ arrivals F j) :
      ρ (Portals.signal F c) = 0 := by rw [away _ a b _ m,z]
  have x : ReaderCount.DualSide F r s X Y ρ :=
    ⟨bx,byy,ind.2.2.2.1,nf,left,right,q.lin,far,same⟩
  have y : ReaderCount.DualSide F s r Y X ρ :=
    ⟨byy,bx,ind.2.2.2.1.symm,ng,right,left,q.lin,far,fun j a b => same j b a⟩
  obtain ⟨P,b,img,fix,cost⟩ := q.ready p
  obtain ⟨Q,c,up,first,v⟩ := x.buyFour rich q b img
  obtain ⟨R,d,raise,second,w⟩ := y.buyFour rich q c (fun _ h => up (img _ h))
  have save : 2 ≤ (F.filter (freeMap F ρ)).length := by
    obtain ⟨g,h,e,m,n⟩ := rz
    exact subLen (show [g,h].Nodup by simp [e])
      (show [g,h] ⊆ F.filter (freeMap F ρ) by
        simp [ReaderCount.member m z,ReaderCount.member n z])
  have repair : Repair R ρ 5 := fun S s u => fix S s (up.trans (raise.trans u))
  refine account p q.lin d (fun _ m => raise (up (img _ m))) (x.same y)
    (x.border y (first.trans raise) second) repair ?_
  unfold ReaderCount.cap4 at v w
  split at v <;> split at w <;> omega

end
end MC.Cut.Strip.Fold.Triad
