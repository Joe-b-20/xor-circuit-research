import OriginRoute
namespace MC.Matching
open MC.Short MC.Sharing MC.Reverse
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000
variable {t : Bool} {gs F T : List Gate} {U V : Word} {x y : Mask} {e a : Int}

theorem tagInput (ok : Run t gs) (least : Least gs.length)
    (r : Record gs (originKey t) U) (i : y ∈ U) (j : y ∈ inputs) :
    Direct (start t) gs y := by
  have fr := freshLeast ok least
  obtain ⟨ps,ss,pe,se,ls,le,nd,_,_,oe,_⟩ := endpoints t
  have on : onWires (start t) (wires gs) := by
    intro w h
    have a : w.1 ∈ primary (start t) := List.mem_map.mpr ⟨w,h,rfl⟩
    rw [ps] at a
    exact ok.2 (List.mem_append.mpr (.inr a))
  obtain ⟨Q,L,u,v,w,b,n,h⟩ := routed gs (start t) ok.1 fr on
  have bq : onWires Q (primary (stop t)) := pe.symm ▸ b
  have ne : (primary (stop t)).Nodup := pe.symm ▸ (List.nodup_append.mp nd).1
  obtain ⟨M,k,z,⟨R,W,last,_⟩,l,_⟩ := finish t Q (stop t) bq (by rw [pe];exact List.Subset.refl _) ne
    (List.all_eq_true.mp oe) (fun i => (w.matrix i).symm.trans (matrix_ok t i))
  have ex := w.next z
  obtain ⟨wf,out,_⟩ := ex.build [] rfl (by rw [ss]; exact List.Subset.refl _)
  rw [List.append_nil] at wf out
  rw [se] at out
  have ok2 : Run (!t) (M++L) := by
    refine ⟨wf,?_⟩
    intro a m
    rcases List.mem_append.mp m with i|i
    · exact List.mem_append.mpr (.inr i)
    exact out i
  have c := least _ _ ok2
  have len : (M++L).length = gs.length := by rw [List.length_append] at c ⊢;omega
  have fresh := freshLeast ok2 (len.symm ▸ least)
  obtain ⟨S,D,first,pass⟩ := h (by rw [List.length_append] at c;omega)
  have eu := nilRecord last.front
  subst R
  have allFlow := first.next last
  simp only [List.append_nil] at allFlow
  have uniq := allFlow.front.unique r ok.1 fr
  subst S
  rcases pass y i with a|a
  · exact False.elim (fresh_outside fresh y (by rw [List.map_append];exact List.mem_append.mpr (.inr a)) j)
  exact a

theorem terminal (t : Bool) :
    ∀ p ∈ start t, p.2 ∈ inputs ∧ p.1 ∈ rows t ∧ p.1 ∉ inputs ∧
      ∀ q ∈ start t, q.2 = p.2 → q.1 = p.1 := by cases t <;> native_decide

theorem taggedOnce (ok : Run t gs) (least : Least gs.length)
    (r : Record gs (originKey t) U) (i : y ∈ U) (p : (x,y) ∈ start t) :
    degreeAt gs x = 1 := by
  obtain ⟨a,b,c,d⟩ := terminal t (x,y) p
  obtain ⟨z,m,k⟩ := tagInput ok least r i a
  have q : z = x := d _ m rfl
  subst z
  rw [(endpoints t).1] at k
  have n : (rows t).Nodup := (List.nodup_append.mp (endpoints t).2.2.2.2.2.2.1).2.1
  have cnt : (rows t).count x = 1 := by rw [n.count,if_pos (show x ∈ rows t from b)]
  have w : x ∈ gs.map val := (List.mem_append.mp (ok.2 (List.mem_append.mpr (.inr b)))).resolve_right c
  have nd : (gs.map val).Nodup := by
    have f := freshLeast ok least
    clear k w least ok r
    induction gs with
    | nil => simp
    | cons g gs ih =>
      rw [List.map_cons]
      exact List.nodup_cons.mpr ⟨fun i => f.1 (tailVal i),ih f.2⟩
  rw [byRole,nd.count,if_pos w]
  omega

/-- In any shortest reversal pair, reusing an output forces the
corresponding input in the other program to have only one incident gate. -/
theorem oneSide (h : Stable F T e a) {p : Mask × Mask} (m : p ∈ boundaryPairs) :
    degreeAt F p.1 = 1 ∨ degreeAt T p.2 = 1 := by
  obtain ⟨U,V,f,_⟩ := h.history
  obtain ⟨i,j⟩ := sides m
  have mt : Least T.length := h.sameLength.symm ▸ h.minimum
  have x := atBoundary h.forward (freshLeast h.forward h.minimum) i (traceCount f p.1).1
  have y := atBoundary h.dual (freshLeast h.dual mt) j (traceCount f p.2).2
  rcases List.mem_append.mp m with l|l
  · by_cases w : degreeAt F p.1 = 1
    · exact .inl w
    have z : (p.2,p.1) ∈ start true := by
      obtain ⟨⟨u,v⟩,k,rfl⟩ := List.mem_map.mp l
      exact k
    have r := f.back
    rw [switchKey] at r
    exact .inr (taggedOnce h.dual mt r (List.count_pos_iff.mp (by omega)) z)
  by_cases w : degreeAt T p.2 = 1
  · exact .inr w
  exact .inl (taggedOnce h.forward h.minimum f.front (List.count_pos_iff.mp (by omega)) l)

#print axioms MC.Matching.oneSide
end MC.Matching
