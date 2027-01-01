import BridgeSpread
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Dense
noncomputable section
open Classical
set_option maxHeartbeats 3900000
variable {gs : List Gate} {h i j e x y z : Mask}

theorem wideDebt (n : Near (h ^^^ i) 4) (p : x ∈ patch gs h) (q : y ∈ patch gs i)
    (r : Near (x ^^^ y) 4) : debt x y = debt h i := by
  obtain ⟨_,a,ma,ha,ra⟩ := patchInfo p
  obtain ⟨_,c,mc,hc,rc⟩ := patchInfo q
  have ac := (atom ma).add (atom mc)
  have e : (a ^^^ c) ^^^ (h ^^^ i) = x ^^^ y := by bv_decide
  have w := smallLaw (atom ma) (atom mc) ac (by decide) (by decide) (by decide) (by decide) rfl
  have k := smallLaw ac n r (by decide) (by decide) (by decide) (by decide) e
  rw [debt,debt,ra,rc,← k,← w]
  bv_decide

theorem forkSpread (fr : Fresh gs) (s : Source gs h i) (t : Source gs h j)
    (ne : debt h i ≠ debt h j) (p : x ∈ patch gs i) (q : y ∈ patch gs j) :
    2*(close gs).length ≤ (holes true gs (close gs)).length + 2 := by
  have u := s.info.2.2.1
  have v := t.info.2.2.1
  have e : (h ^^^ i) ^^^ (h ^^^ j) = i ^^^ j := by bv_decide
  have n : Near (i ^^^ j) 4 := e ▸ u.add v
  have w := smallLaw u v n (by decide) (by decide) (by decide) (by decide) e
  have nz : debt i j ≠ 0 := by
    rw [debt,← w];unfold debt at ne;bv_decide
  have m := cutSize (gs:=gs) (A:=[x]) (B:=[y]) (t:=1) (by simp) (by simp) rfl rfl
    (by
      simpa only [Off,List.forall_mem_singleton] using (apart (gs:=gs) n nz x p y q))
    (show (close gs).Nodup from (aND fr).filter _) (by simp [patchClose _ _ p])
    (by simp [patchClose _ _ q]) (by
      intro z l x' a y' c r k
      rw [List.mem_singleton.mp a] at r
      rw [List.mem_singleton.mp c] at k
      have xy : Near (x ^^^ y) 4 :=
        (show (x ^^^ z) ^^^ (y ^^^ z) = x ^^^ y by bv_decide) ▸ (linked r).add (linked k)
      exact noCommon (patchInfo p).1 (patchInfo q).1 (shortInfo _ l)
        (by rw [wideDebt n p q xy];exact nz) r k)
  simpa using m

theorem covers (fr : Fresh gs) (a : Weak gs) (d : (far gs).length = 2)
    (m : h ∈ shadow gs) (s : (patch gs h).length = 0) :
    ∀ e ∈ far gs, At gs e h := by
  intro e t
  refine ⟨m,?_⟩
  have v := a h m
  have k := splitPatch gs h
  by_cases u : e ∈ longAt gs h
  · exact (linkMem.mp u).2
  have y := subLen (List.nodup_cons.mpr ⟨u,longND fr h⟩) (List.cons_subset.mpr ⟨t,longSub gs h⟩)
  rw [List.length_cons] at y
  omega

theorem twoLong (ok : Run true gs) (fr : Fresh gs) (a : Weak gs) (b1 : b gs ≤ 1)
    (d : (far gs).length = 2) :
    2*(close gs).length ≤ (holes true gs (close gs)).length + 2 := by
  by_cases m : ∃ h ∈ shadow gs, (patch gs h).length = 0
  · obtain ⟨h,r,l⟩ := m
    have p := covers fr a d r l
    have good (i) (s : Source gs h i) : ∃ x, x ∈ patch gs i := by
      apply List.exists_mem_of_length_pos
      apply Nat.lt_of_not_ge;intro z
      have hi := s.info.2.2.2.2.1
      have q := covers fr a d s.info.2.1 (by omega)
      obtain ⟨e,t,_,_,_⟩ := s
      obtain ⟨mh,oh⟩ := helperOk (List.mem_filter.mp r).1
      have mi := (helperOk (List.mem_filter.mp (q e t).1).1).1
      have u : far gs ⊆ [e] := fun x j => List.mem_singleton.mpr
        (oneCommon ok.1 fr mh mi hi oh (p x j).2 (p e t).2 (q x j).2 (q e t).2)
      have := subLen (show (far gs).Nodup from (aND fr).filter _) u
      simp only [List.length_cons,List.length_nil] at this;omega
    obtain ⟨x,i,y,j,s,t,ne⟩ := two ok b1 (f:=fun _ => h) (fun e y _ => p e y)
    have hx : x = h := by obtain ⟨_,_,r,_⟩ := s;exact r
    have hy : y = h := by obtain ⟨_,_,r,_⟩ := t;exact r
    subst x;subst y
    obtain ⟨v,z⟩ := good i s.src
    obtain ⟨w,k⟩ := good j t.src
    exact forkSpread fr s.src t.src ne z k
  obtain ⟨h,i,s⟩ := clash ok (by omega)
  have good (j) (k : j ∈ shadow gs) : 1 ≤ (patch gs j).length :=
    Nat.lt_of_not_ge (fun z => m ⟨j,k,by omega⟩)
  simpa using neighborhood fr s (good _ s.info.1) (good _ s.info.2.1)
end
#print axioms MC.Bridge.twoLong
end MC.Bridge
