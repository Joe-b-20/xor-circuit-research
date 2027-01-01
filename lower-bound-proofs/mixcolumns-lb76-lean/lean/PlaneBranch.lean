import PlaneSound

namespace MC.Side.PlaneScan
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
variable {S : List Low} {K J : List Val} {x y t : Val}

theorem needMore (s : Solvable S (K ++ J)) (a : spans S)
    (m : t ∈ targets.filter fun u => !S.contains (low u))
    (q : missing K t) :
    ∃ x ∈ J, x ∉ pool ∧ t ^^^ x ∈ (pool ++ K) ++ J := by
  obtain ⟨d,l⟩ := List.mem_filter.mp m
  obtain ⟨x,u,v,w⟩ := required s a d (by simpa using l)
  rw [← List.append_assoc] at w
  rcases List.mem_append.mp u with k|j
  · rcases List.mem_append.mp w with r|r
    · have h : common (t ^^^ x) || K.contains (t ^^^ x) :=
        Bool.or_eq_true_iff.mpr ((List.mem_append.mp r).imp (common_ok _).mpr List.contains_iff_mem.mpr)
      have b : K.any (fun z => common (t ^^^ z) || K.contains (t ^^^ z)) := List.any_eq_true.mpr ⟨x,k,h⟩
      rw [missing,b] at q;contradiction
    have nz : t ^^^ x ∉ pool := by
      intro bad
      have b : K.any (fun z => common (t ^^^ z) || K.contains (t ^^^ z)) := List.any_eq_true.mpr
        ⟨x,k,Bool.or_eq_true_iff.mpr (.inl ((common_ok _).mpr bad))⟩
      rw [missing,b] at q;contradiction
    exact ⟨_,r,nz,by rw [show t ^^^ (t ^^^ x) = x by bv_decide]
                     exact List.mem_append_left _ (List.mem_append_right _ k)⟩
  exact ⟨_,j,v,w⟩

theorem removeOne (s : Solvable S (K ++ J)) (m : x ∈ J) : Solvable S ((x::K) ++ J.erase x) := by
  apply solvableEquiv s
  intro w
  rw [List.mem_append,(List.perm_cons_erase m).mem_iff]
  simp only [List.mem_append,List.mem_cons]
  grind

theorem mem_vals : ∀ x : Val, x ∈ vals := by native_decide

theorem removeTwo (s : Solvable S (K ++ J)) (m : x ∈ J) (r : y ∈ J)
    (xy : x < y) (nx : x ∉ pool) (ny : y ∉ pool) (e : t ^^^ x = y)
    (b : vals.all fun x =>
        let y := t ^^^ x
        !(x < y) || common x || common y || branch S (check S) (J.length-2) (x::y::K)) :
    Solvable S ((x::y::K) ++ (J.erase y).erase x) ∧
    branch S (check S) ((J.erase y).erase x).length (x::y::K) ∧
    ((J.erase y).erase x).length < J.length := by
  have k := (List.mem_erase_of_ne (show x ≠ y by bv_decide)).mpr m
  have len : ((J.erase y).erase x).length = J.length-2 := by
    rw [List.length_erase_of_mem k,List.length_erase_of_mem r];omega
  refine ⟨removeOne (removeOne s r) k,?_,by have := List.length_pos_of_mem m;omega⟩
  have q := List.all_eq_true.mp b x (mem_vals x)
  have t1 : ¬common x := fun u => nx ((common_ok _).mp u)
  have t2 : ¬common y := fun u => ny ((common_ok _).mp u)
  rw [len]
  simpa [e,xy,t1,t2] using q

theorem safe (n : Nat) (s : Solvable S (K ++ J)) (a : spans S) (l : J.length = n)
    (c : branch S (check S) n K) : False := by
  induction n using Nat.strongRecOn generalizing K J with
  | ind n ih =>
    cases n with
    | zero =>
      rw [branch] at c
      rcases Bool.or_eq_true_iff.mp c with b|b
      · obtain ⟨t,m,q⟩ := List.any_eq_true.mp b
        obtain ⟨x,u,_⟩ := needMore s a m q
        have := List.length_pos_of_mem u
        omega
      rw [List.eq_nil_of_length_eq_zero l,List.append_nil] at s
      rcases Bool.or_eq_true_iff.mp b with e|e
      · exact block_ok a e s
      exact block_ok (by decide) e s
    | succ n =>
      rw [branch] at c
      have one {x : Val} (m : x ∈ J) (r : branch S (check S) n (x::K)) : False :=
        ih n (by omega) (removeOne s m) (by rw [List.length_erase_of_mem m];omega) r
      split at c
      · obtain ⟨x,m⟩ := List.exists_mem_of_length_pos (show 0 < J.length by omega)
        exact one m (List.all_eq_true.mp c _ (mem_vals _))
      rename_i t h
      obtain ⟨x,m,nx,r⟩ := needMore s a (List.mem_of_find?_eq_some h) (List.find?_some h)
      obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp c
      have single (j : t ^^^ x ∈ pool ++ K) : False := by
        have b := List.all_eq_true.mp u _ j
        rw [show t ^^^ (t ^^^ x) = x by bv_decide] at b
        exact one m ((Bool.or_eq_true_iff.mp b).resolve_left (fun d => nx ((common_ok _).mp d)))
      rcases List.mem_append.mp r with j|j
      · exact single j
      have ny : t ^^^ x ∉ pool := fun d => single (List.mem_append_left _ d)
      have t0 : t ≠ 0 := fun e => (show (0 : Val) ∉ targets by decide)
        (e ▸ (List.mem_filter.mp (List.mem_of_find?_eq_some h)).1)
      have neq : x ≠ t ^^^ x := by bv_decide
      have len := List.length_pos_of_mem ((List.mem_erase_of_ne neq).mpr m :
        x ∈ J.erase (t ^^^ x))
      rw [List.length_erase_of_mem j] at len
      have b := (Bool.or_eq_true_iff.mp v).resolve_left (by simp;omega)
      rw [show n-1 = J.length-2 by omega] at b
      by_cases o : x < t ^^^ x
      · obtain ⟨sol,br,le⟩ := removeTwo s m j o nx ny rfl b
        exact ih _ (by omega) sol rfl br
      obtain ⟨sol,br,le⟩ := removeTwo s j m (by bv_decide) ny nx (t:=t) (by bv_decide) b
      exact ih _ (by omega) sol rfl br

end MC.Side.PlaneScan
