import ThinCore
import ThinCheck

namespace MC.ThinFace

inductive Reach (B H : List V) : V → Prop
| base {x} : x ∈ B → Reach B H x
| step {x y} : Reach B H x → Reach B H y → (x ^^^ y ∈ T ∨ x ^^^ y ∈ H) → Reach B H (x ^^^ y)

variable {B H D W : List V} {x y t : V}

theorem Reach.move {Q J : List V} (a : B ⊆ Q) (b : ∀ h ∈ H, h ∈ Q ∨ h ∈ J)
    (r : Reach B H t) : Reach Q J t := by
  induction r with
  | base m => exact .base (a m)
  | step _ _ m i j =>
    rcases m with m|m
    · exact .step i j (.inl m)
    rcases b _ m with m|m
    · exact .base m
    exact .step i j (.inr m)

theorem Reach.mem (r : Reach B H t) : t ∈ B ∨ t ∈ T ∨ t ∈ H := by
  cases r with
  | base m => exact .inl m
  | step _ _ m => exact .inr m

def Works (B H : List V) := ∀ t ∈ T, Reach B H t

theorem Works.lift {Q : List V} (w : Works B H) (s : B ⊆ Q) : Works Q H :=
  fun t m => (w t m).move s (fun _ z => .inr z)

theorem Works.pay (w : Works B H) (h : V) : Works (h::B) (H.erase h) := by
  intro t m
  apply (w t m).move (by simp)
  intro u z
  by_cases e : u = h
  · exact .inl (by simp [e])
  exact .inr ((List.mem_erase_of_ne e).mpr z)

theorem pairOf (a : x ∈ B) (b : y ∈ B) : pair B (x ^^^ y) = true := by
  apply List.any_eq_true.mpr
  exact ⟨x,a,List.contains_iff_mem.mpr (by rw [show (x ^^^ y) ^^^ x = y by bv_decide]; exact b)⟩

def Closed (B : List V) := ∀ t ∈ T, pair B t → t ∈ B

theorem closeSound (n : Nat) (B : List V)
    (fuel : (T.filter (fun t => !B.contains t)).length ≤ n) :
    B ⊆ close n B ∧ Closed (close n B) := by
  induction n generalizing B with
  | zero =>
    rw [close]
    refine ⟨fun _ m => m, ?_⟩
    intro t m _
    apply Classical.byContradiction; intro e
    have a : t ∈ T.filter (fun t => !B.contains t) := List.mem_filter.mpr ⟨m,by simp [e]⟩
    rw [List.length_eq_zero_iff.mp (by omega : (T.filter (fun t => !B.contains t)).length = 0)] at a
    simp at a
  | succ n ih =>
    rw [close]
    split
    · rename_i z
      refine ⟨fun _ m => m, ?_⟩
      intro t m p
      apply Classical.byContradiction; intro e
      exact List.find?_eq_none.mp z _ m (by simp [enter,e,p])
    rename_i t z
    have tT := List.mem_of_find?_eq_some z
    have tB : (!B.contains t) = true := (Bool.and_eq_true _ _).mp (show enter B t from List.find?_some z) |>.1
    have dec : ((T.filter (fun t => !B.contains t)).filter (fun u => u != t)).length <
        (T.filter (fun t => !B.contains t)).length := List.length_filter_lt_length_iff_exists.mpr
      ⟨t,List.mem_filter.mpr ⟨tT,tB⟩,by simp⟩
    have eq : T.filter (fun u => !(t::B).contains u) =
        (T.filter (fun t => !B.contains t)).filter (fun u => u != t) := by
      rw [List.filter_filter]
      congr 1
      funext u
      by_cases h : u = t <;> simp [h]
    obtain ⟨a,b⟩ := ih (t::B) (by rw [eq];omega)
    exact ⟨fun _ m => a (List.mem_cons_of_mem _ m), b⟩

theorem closeEight (B : List V) : B ⊆ close 8 B ∧ Closed (close 8 B) :=
  closeSound 8 B (Nat.le_trans (List.length_filter_le _ _) (by decide : T.length ≤ 8))

theorem cand (a : x ∈ B) (b : y ∈ B) (v : active (x ^^^ y) = true) :
    x ^^^ y ∈ candidates B := by
  rcases (show x < y ∨ x = y ∨ y < x by bv_decide) with xy|xy|xy
  · exact List.mem_flatMap.mpr ⟨x,a,List.mem_map.mpr ⟨y,List.mem_filter.mpr
      ⟨b,decide_eq_true xy⟩,rfl⟩⟩
  · subst y
    simp [active] at v
  exact List.mem_flatMap.mpr ⟨y,b,List.mem_map.mpr ⟨x,List.mem_filter.mpr
    ⟨a,decide_eq_true xy⟩,by bv_decide⟩⟩

def Admits (H : List V) := ∀ h ∈ H, active h = true
def Avoids (H D : List V) := ∀ h ∈ H, h ∉ D

theorem opening (c : Closed B) (a : Admits H) (w : Works B H) (m : missing B) :
    ∃ h ∈ H, h ∉ B ∧ h ∈ candidates B ∧ pair B h := by
  obtain ⟨t,u,v⟩ := List.any_eq_true.mp m
  have n : t ∉ B := by simpa using v
  have r := w t u
  clear u v
  induction r with
  | base e => contradiction
  | step l r o i j =>
    rename_i x y
    by_cases b : x ∈ B
    · by_cases d : y ∈ B
      · have p := pairOf b d
        rcases o with e|e
        · exact (n (c _ e p)).elim
        exact ⟨_,e,n,cand b d (a _ e),p⟩
      exact j d
    exact i b

theorem testSound (L : List V) (f : List V → List V → Bool)
    (a : Admits H) (d : Avoids H D) (ok : test B f L D)
    (z : ∃ h ∈ H, h ∉ B ∧ h ∈ L) :
    ∃ h ∈ H, ∃ J, Avoids H J ∧ f (h::B) J := by
  induction L generalizing D with
  | nil => simp at z
  | cons x xs ih =>
    rw [test] at ok
    by_cases m : x ∈ H ∧ x ∉ B
    · have n := d x m.1
      simp [a _ m.1,m.2,n] at ok
      exact ⟨x,m.1,D,d,ok.1⟩
    have z' : ∃ h ∈ H, h ∉ B ∧ h ∈ xs := by
      obtain ⟨h,t,u,v⟩ := z
      rcases List.mem_cons.mp v with rfl|e
      · exact (m ⟨t,u⟩).elim
      exact ⟨_,t,u,e⟩
    split at ok
    · exact ih d ok z'
    rename_i no
    simp only [Bool.or_eq_true, List.contains_iff_mem] at no
    apply ih _ (Bool.and_eq_true _ _ |>.mp ok).2 z'
    intro h t q
    rcases List.mem_cons.mp q with rfl|e
    · exact m ⟨t,fun j => no (.inl (.inr j))⟩
    exact d h t e

theorem zeroSound (w : Works B []) (s : finish B) : False := by
  obtain ⟨u,c⟩ := closeEight B
  obtain ⟨_,q,_⟩ := opening c (by simp [Admits]) (w.lift u) s
  contradiction

theorem eraseZero (l : H.length ≤ 1) (m : x ∈ H) : H.erase x = [] :=
  List.length_eq_zero_iff.mp (by rw [List.length_erase_of_mem m];omega)

theorem gapChoice (w : Works B H) (l : H.length ≤ 1) (m : t ∈ T)
    (g : gap B (B ++ T) t) (u : x ∈ H) :
    x ∉ B ++ T ∧ ∃ y ∈ B ++ T, t ^^^ y = x := by
  have f (v : V) (r : Reach B H v) : v ∈ B ++ T ∨ v = x := by
    rcases r.mem with e|e|e
    · exact .inl (List.mem_append_left _ e)
    · exact .inl (List.mem_append_right _ e)
    by_cases j : v = x
    · exact .inr j
    have k := (List.mem_erase_of_ne j).mpr e
    rw [eraseZero l u] at k
    contradiction
  simp only [gap,Bool.and_eq_true,Bool.not_eq_true'] at g
  have n : t ≠ 0 := fun j => (by decide : (0 : V) ∉ T) (j ▸ m)
  cases w t m with
  | base e => simp [e] at g
  | step i j hm =>
    rename_i r s
    have no (a : r ∈ B ++ T) (b : s ∈ B ++ T) : False := by
      have k := pairOf a b
      rw [g.2] at k
      contradiction
    rcases f _ i with e|e <;> rcases f _ j with k|k
    · exact (no e k).elim
    · subst s
      exact ⟨no e,r,e,by bv_decide⟩
    · subst r
      exact ⟨fun q => no q k,s,k,by bv_decide⟩
    · subst r; subst s; simp at n

theorem lastSound (w : Works B H) (l : H.length ≤ 1) (a : Admits H) (d : Avoids H D)
    (c : Closed B) (m : missing B) (s : last B D) : False := by
  obtain ⟨h,e,n,v,r⟩ := opening c a w m
  unfold last at s
  dsimp only at s
  split at s
  · obtain ⟨x,u,_,_,q⟩ := testSound _ _ a d s ⟨_,e,n,v⟩
    have y := w.pay x
    rw [eraseZero l u] at y
    exact zeroSound y q
  rename_i t z
  obtain ⟨k,y,b,i⟩ := gapChoice w l (List.mem_of_find?_eq_some z) (List.find?_some z) e
  have q := List.all_eq_true.mp s y b
  have v := w.pay h
  rw [eraseZero l e] at v
  exact zeroSound v (by simpa [i,k,d _ e,a _ e,r] using q)

theorem scanSound (n : Nat) (w : Works B H) (l : H.length ≤ n) (a : Admits H)
    (d : Avoids H D) (s : scan n B D) : False := by
  induction n generalizing B D H with
  | zero =>
    rw [List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero l)] at w
    exact zeroSound w s
  | succ n ih =>
    obtain ⟨u,c⟩ := closeEight B
    have w' := w.lift u
    cases n with
    | zero =>
      rw [scan,Bool.and_eq_true] at s
      exact lastSound w' l a d c s.1 s.2
    | succ n =>
      rw [scan,Bool.and_eq_true] at s
      obtain ⟨_,e,j,k,_⟩ := opening c a w' s.1
      obtain ⟨x,b,J,v,r⟩ := testSound _ _ a d s.2 ⟨_,e,j,k⟩
      exact ih (w'.pay x) (by rw [List.length_erase_of_mem b];omega)
        (fun _ m => a _ (List.mem_of_mem_erase m))
        (fun _ m => v _ (List.mem_of_mem_erase m)) r

theorem cover {Y : List (BitVec 4)} (y : Y ⊆ yy) (l : Y.length ≤ 3) :
    ∃ Z ∈ triples, Y ⊆ Z := by
  have a : ∀ i ∈ yy, ∀ j ∈ yy, ∀ k ∈ yy, ∃ Z ∈ triples, [i,j,k] ⊆ Z := by native_decide
  have z : (3 : BitVec 4) ∈ yy := by decide
  match Y with
  | [] => exact ⟨[3,5,6],by decide, by simp⟩
  | [i] =>
    obtain ⟨Z,u,v⟩ := a i (y (by simp)) _ z _ z
    exact ⟨Z,u,List.Subset.trans (by simp) v⟩
  | [i,j] =>
    obtain ⟨Z,u,v⟩ := a i (y (by simp)) j (y (by simp)) _ z
    exact ⟨Z,u,List.Subset.trans (by simp) v⟩
  | [i,j,k] => exact a i (y (by simp)) j (y (by simp)) k (y (by simp))
  | _::_::_::_::_ => simp at l

/-- For all free high supplies with at most three nonzero even masks, a
    single face requires at least six active helpers. -/
theorem six {Y : List (BitVec 4)} {H : List V} (y : Y ⊆ yy) (l : Y.length ≤ 3)
    (a : ∀ h ∈ H, active h = true) (w : ∀ t ∈ T, Reach (start Y) H t) : 6 ≤ H.length := by
  obtain ⟨Z,u,v⟩ := cover y l
  have inc : start Y ⊆ start Z := by
    intro x z
    rcases List.mem_append.mp z with m|m
    · exact List.mem_append_left _ m
    obtain ⟨r,k,rfl⟩ := List.mem_map.mp m
    exact List.mem_append_right _ (List.mem_map_of_mem (v k))
  exact Nat.le_of_not_gt (fun h => scanSound 5 (Works.lift w inc) (by omega) a
    (by simp [Avoids]) (List.all_eq_true.mp checked Z u))

#print axioms six
end MC.ThinFace
