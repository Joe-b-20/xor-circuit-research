import BridgeDegree
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 4300000
variable {gs : List Gate} {h i j e x y z : Mask}

def Weak (gs : List Gate) := ∀ h ∈ shadow gs, 2 ≤ uCount true gs h

theorem weak (c : Top gs) (least : Least gs.length) (a : HH true gs ≤ 1) : Weak gs := by
  intro h m
  obtain ⟨k,v⟩ := List.mem_filter.mp m
  have e : rCount true gs h = 0 := of_decide_eq_true v
  have := degreeFloor c.ok least c.use k
  omega

theorem threeSpread {Q : Word} (n : Q.Nodup) (s : ∀ w ∈ Q, Near w 4)
    (a : x ∈ Q) (c : y ∈ Q) (d : z ∈ Q)
    (p : debt x y ≠ 0) (q : debt x z ≠ 0) (r : debt y z ≠ 0) :
    4*Q.length ≤ (holes true gs Q).length + 6 := by
  have nx := s x a
  have ny := s y c
  have nz := s z d
  have ab : ¬ (x = y ∨ Five.Link true gs x y) := fun t => noPair nx ny p (linked t)
  have ac : ¬ (x = z ∨ Five.Link true gs x z) := fun t => noPair nx nz q (linked t)
  have bc : ¬ (y = z ∨ Five.Link true gs y z) := fun t => noPair ny nz r (linked t)
  have xy : x ≠ y := fun t => ab (.inl t)
  have xz : x ≠ z := fun t => ac (.inl t)
  have yz : y ≠ z := fun t => bc (.inl t)
  by_cases k : ∃ w ∈ Q, w ∉ [x,y,z]
  · obtain ⟨w,m,l⟩ := k
    simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at l
    have nw := s w m
    have cut {u v : Mask} (iu : u ∈ Q) (iv : v ∈ Q) (e : u ≠ v)
        (wu : w ≠ u) (wv : w ≠ v) (a' : ¬ Five.Link true gs u w) (b' : ¬ Five.Link true gs v w) :
        4 + (holes true gs (Q.erase w)).length ≤ (holes true gs Q).length := by
      apply Dense.remove (W:=[u,v]) n m (by simp [e]) (by simp [iu,iv]) (by simp [wu,wv])
      intro b j t
      simp only [List.mem_cons,List.not_mem_nil,or_false] at j
      rcases j with rfl|rfl
      · exact a' t.sym
      exact b' t.sym
    have v : 4 + (holes true gs (Q.erase w)).length ≤ (holes true gs Q).length := by
      by_cases b : Five.Link true gs x w
      · exact cut c d yz l.2.1 l.2.2 (fun t => noCommon nx ny nw p (.inr b) (.inr t))
          (fun t => noCommon nx nz nw q (.inr b) (.inr t))
      by_cases g : Five.Link true gs y w
      · exact cut a d xz l.1 l.2.2 b (fun t => noCommon ny nz nw r (.inr g) (.inr t))
      exact cut a c xy l.1 l.2.1 b g
    have t := threeSpread (n.erase w) (fun _ j => s _ (List.mem_of_mem_erase j))
      ((List.mem_erase_of_ne (Ne.symm l.1)).mpr a) ((List.mem_erase_of_ne (Ne.symm l.2.1)).mpr c)
      ((List.mem_erase_of_ne (Ne.symm l.2.2)).mpr d) p q r
    rw [List.length_erase_of_mem m] at t
    omega
  have b := subLen (ys:=[x,y,z]) n (fun w m => Classical.byContradiction (fun j => k ⟨w,m,j⟩))
  have cut := Dense.remove (t:=true) (gs:=gs) (W:=[y,z]) n a (by simp [yz])
    (by simp [c,d]) (by simp [xy,xz]) (by
      intro w j t
      simp only [List.mem_cons,List.not_mem_nil,or_false] at j
      rcases j with rfl|rfl
      · exact ab (.inr t)
      exact ac (.inr t))
  have u := (List.mem_erase_of_ne xy.symm).mpr c
  have v := (List.mem_erase_of_ne xz.symm).mpr d
  have cut' := Dense.remove (t:=true) (gs:=gs) (W:=[z]) (n.erase x) u (by simp)
    (by simp [v]) (by simp [yz]) (by
      intro w j t
      rw [List.mem_singleton.mp j] at t
      exact bc (.inr t))
  simp only [List.length_cons,List.length_nil] at b cut cut'
  omega
termination_by Q.length
decreasing_by rw [List.length_erase_of_mem m];have := List.length_pos_of_mem m;omega

theorem shortInfo (x) (m : x ∈ close gs) : Near x 4 := of_decide_eq_true (List.mem_filter.mp m).2

theorem oneLong (ok : Run true gs) (fr : Fresh gs) (a : Weak gs) (b1 : b gs ≤ 1)
    (d : (far gs).length = 1) :
    4*(close gs).length ≤ (holes true gs (close gs)).length + 6 := by
  have find (h) (m : h ∈ shadow gs) : ∃ x, x ∈ patch gs h := by
    have := subLen (longND fr h) (longSub gs h)
    have := splitPatch gs h
    have := a h m
    exact List.exists_mem_of_length_pos (by omega)
  obtain ⟨e,_,h,i,j,p,q,r,u,v,w⟩ := tripleNeeded ok (by omega)
  obtain ⟨x,m⟩ := find h p.1
  obtain ⟨y,n⟩ := find i q.1
  obtain ⟨z,l⟩ := find j r.1
  have ne {h i x y} (p : At gs e h) (q : At gs e i) (m : x ∈ patch gs h) (n : y ∈ patch gs i)
      (u : asks e h ≠ asks e i) : debt x y ≠ 0 := by
    rw [patchDebt (requestPair p q).1 m n,← (requestPair p q).2]
    exact fun t => u (by bv_decide)
  exact threeSpread ((aND fr).filter _) shortInfo (patchClose _ _ m) (patchClose _ _ n)
    (patchClose _ _ l) (ne p q m n u) (ne p r m l v) (ne q r n l w)
end
#print axioms MC.Bridge.oneLong
end MC.Bridge
