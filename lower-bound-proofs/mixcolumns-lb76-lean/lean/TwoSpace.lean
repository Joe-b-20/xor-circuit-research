import TwoBlock
namespace MC.Side
namespace TwoBlock
variable {x y t : Val} {a b : BitVec 4} {D R : List Val}

theorem apart : (base ++ targets).all (fun u => (base ++ targets).all (fun v =>
    decide (u = 0 ∨ v = 0 ∨ u ^^^ v ∉ targets))) = true := by native_decide

theorem remains (s : D ⊆ targets) (z : ∀ t ∈ R, t ∉ D ∧ t ∈ targets ∧ locked x y R t)
    (w : ReachWith [x,y] ([x,y] ++ D) t) :
    possible x y R t := by
  have normal {u} (m : u ∈ base ++ targets) (h : u ∉ R) : possible x y R u := by
    rcases List.mem_append.mp m with f|f <;> simp [possible,f,h]
  have seed {u} (m : u ∈ [x,y]) : possible x y R u := by
    simp at m
    rcases m with rfl|rfl <;> simp [possible]
  have split {u} (m : possible x y R u) : u = x ∨ u = y ∨ u ∈ base ++ targets := by
    simp [possible] at m
    grind
  induction w with
  | base m => simp [possible,m]
  | seed m =>
    rcases List.mem_append.mp m with a|a
    · exact seed a
    exact normal (List.mem_append.mpr (.inr (s a))) (fun b => (z _ b).1 a)
  | @step u v _ _ h p q =>
    rcases h with d|d
    · by_cases m : u ^^^ v ∈ R
      · obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp (z _ m).2.2
        have l : ¬possible x y R (x ^^^ (u ^^^ v)) := by intro k; simp [k] at e
        have r : ¬possible x y R (y ^^^ (u ^^^ v)) := by intro k; simp [k] at f
        rcases split p with a|a|a
        · exact (l (by rwa [show x ^^^ (u ^^^ v) = v by bv_decide])).elim
        · exact (r (by rwa [show y ^^^ (u ^^^ v) = v by bv_decide])).elim
        rcases split q with b|b|b
        · exact (l (by rwa [show x ^^^ (u ^^^ v) = u by bv_decide])).elim
        · exact (r (by rwa [show y ^^^ (u ^^^ v) = u by bv_decide])).elim
        have k := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp apart u a) v b)
        rcases k with rfl|rfl|bad
        · simpa using q
        · simpa using p
        exact (bad d).elim
      exact normal (List.mem_append.mpr (.inr d)) m
    exact seed d

theorem impossible (s : D ⊆ targets) (z : ∀ t ∈ R, t ∉ D ∧ t ∈ targets ∧ locked x y R t)
    (w : ∀ t ∈ targets, ReachWith [x,y] ([x,y] ++ D) t) (m : t ∈ R) : False := by
  obtain ⟨_,a,k⟩ := z _ m
  have p := remains s z (w _ a)
  have n : t ∉ base :=
    of_decide_eq_true (List.all_eq_true.mp
      (show targets.all (fun t => decide (t ∉ base)) = true by native_decide) t a)
  have q : t = x ∨ t = y := by simpa [possible,m,n] using p
  rcases q with rfl|rfl <;> simp [locked,possible,base] at k

theorem finish (s : D ⊆ targets) (z : D ⊆ plane a b)
    (w : ∀ t ∈ targets, ReachWith [x,y] ([x,y] ++ D) t) : False := by
  have inc : required x y ⊆ plane a b := by
    intro t m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    apply z
    apply Classical.byContradiction; intro n
    exact impossible (R:=[t]) s (by simpa using And.intro n (And.intro u v)) w List.mem_cons_self
  have nd : (required x y).Nodup := (show targets.Nodup by native_decide).filter _
  have k := Nat.le_trans (MC.Reverse.subLen nd inc) (size a b)
  have e := (Bool.or_eq_true_iff.mp (checked x y)).resolve_left (by simp [Nat.not_lt.mpr k])
  have d := List.all_eq_true.mp (List.all_eq_true.mp e a.toNat
    (List.mem_range.mpr a.isLt)) b.toNat (List.mem_range.mpr b.isLt)
  simp only [BitVec.ofNat_toNat] at d
  have h : (required x y).all (plane a b).contains = true :=
    List.all_eq_true.mpr fun _ m => List.contains_iff_mem.mpr (inc m)
  have j := (Bool.or_eq_true_iff.mp d).resolve_left (by simp [h])
  obtain ⟨e,f⟩ := Bool.and_eq_true_iff.mp j
  let L := shrink x y 8 (targets.filter fun t => !(plane a b).contains t)
  have nz : 0 < L.length := by
    change (!L.isEmpty) = true at e
    simpa [List.length_pos_iff] using e
  obtain ⟨u,v⟩ := List.exists_mem_of_length_pos nz
  apply impossible s _ w v
  intro t m
  obtain ⟨a,k⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp f _ m)
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp a
  exact ⟨fun q => by simp [z q] at b,
    List.contains_iff_mem.mp c,k⟩
end TwoBlock

theorem twoSpace {a b : BitVec 4} {H D : List Val} (n : H.length = 2) (s : D ⊆ targets)
    (z : ∀ t ∈ D, t.extractLsb' 0 4 ∈ [0,a,b,a ^^^ b])
    (w : ∀ t ∈ targets, ReachWith H (H ++ D) t) : False := by
  obtain ⟨x,y,rfl⟩ : ∃ x y, H = [x,y] := by
    match H with
    | [x,y] => exact ⟨x,y,rfl⟩
    | [] | [_] | _::_::_::_ => simp at n
  exact TwoBlock.finish (a:=a) (b:=b) s
    (fun _ m => List.mem_filter.mpr ⟨s m,List.contains_iff_mem.mpr (z _ m)⟩) w
#print axioms twoSpace
end MC.Side
