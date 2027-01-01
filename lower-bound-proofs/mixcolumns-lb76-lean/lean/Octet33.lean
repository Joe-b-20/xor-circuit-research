import EvenRise

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Triple (act quiet)
open TwoGap.Shear (odd move Conflict)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {x y z w e : Mask} {u : Nib}

private theorem eachBit (h : u ∈ ([1,2,4,8] : List Nib)) :
    TwoGap.Shear.parity u ∧ (∀ a b : Nib, (a ^^^ b) &&& u ≠ 0 →
        a &&& u ≠ 0 ∧ b &&& u = 0 ∨ b &&& u ≠ 0 ∧ a &&& u = 0) := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> constructor <;> first | decide | (intros; bv_decide)

private theorem singleStep (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    (pu : TwoGap.Shear.parity u) (_mx : x ∈ wires F) (my : y ∈ wires F)
    (mz : z ∈ wires F) (ez : z = x ^^^ y) (hx : ¬act x ∧ nib 7 x = u)
    (hy : nib 7 y &&& u = 0) (hn : ¬act y) :
    ¬act z ∧ nib 7 z = u := by
  have az : ¬act z := by
    have ax := hx.1
    unfold act at ax hn ⊢
    bv_decide
  have nz : nib 7 z = u ^^^ nib 7 y := by rw [ez,nibXor,hx.2]
  by_cases h : nib 7 y = 0
  · exact ⟨az,by rw [nz,h];bv_decide⟩
  have oy : odd y := by
    cases q : odd y
    · have := anyEven34 ok my hn h q;omega
    rfl
  have hnz : nib 7 z ≠ 0 := by
    unfold TwoGap.Shear.parity at pu
    bv_decide
  have ev : odd z = false := by
    unfold odd at oy ⊢
    unfold TwoGap.Shear.parity at pu oy ⊢
    bv_decide
  have := anyEven34 ok mz az hnz ev
  omega

/-- At the projected charge of 33, each of the four high input bits enters an
    active wire directly, possibly after gates invisible in the projection. -/
theorem singleEntries33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    (hu : u ∈ ([1,2,4,8] : List Nib)) : ∃ g ∈ F, Entry g u := by
  apply Classical.byContradiction;intro no
  obtain ⟨pu,cross⟩ := eachBit hu
  have prop (x : Mask) (m : x ∈ wires F) :
      nib 7 x &&& u ≠ 0 → ¬act x ∧ nib 7 x = u := by
    apply ancestors (P:= fun z => nib 7 z &&& u ≠ 0 → ¬act z ∧ nib 7 z = u) ok.1 _ _ m
    · intro y h _
      have t : ([1,2,4,8] : List Nib).all (fun b => inputs.all (fun v =>
          decide (nib 7 v &&& b ≠ 0 → ¬act v ∧ nib 7 v = b))) := by native_decide
      exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp t _ hu) _ h)
    intro g mg a b c
    have l := allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)
    have r := allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)
    have v := allWires ok.1 mg (by simp [eqn] : val g ∈ eqn g)
    rw [show nib 7 (val g) = nib 7 g.1 ^^^ nib 7 g.2 from nibXor _ _ _] at c
    rcases cross _ _ c with ⟨h,k⟩|⟨h,k⟩
    · exact singleStep ok cap pu l r v rfl (a h) k (fun t => no ⟨g,mg,.inl ⟨a h,t⟩⟩)
    · exact singleStep ok cap pu r l v (BitVec.xor_comm ..) (b h) k (fun t => no ⟨g,mg,.inr ⟨b h,t⟩⟩)
  have tab : ([1,2,4,8] : List Nib).all (fun b =>
      outputs.any (fun y => decide (nib 7 y &&& b ≠ 0 ∧ nib 7 y ≠ b))) := by native_decide
  obtain ⟨y,m,h⟩ := List.any_eq_true.mp (List.all_eq_true.mp tab _ hu)
  obtain ⟨a,b⟩ := of_decide_eq_true h
  exact b (prop _ (ok.2 _ m) a).2

private theorem entryConflict (mx : x ∈ wires F) (mz : z ∈ wires F)
    (ex : act x) (ey : ¬act y ∧ nib 7 y = u) (ez : z = y ^^^ x)
    (pu : TwoGap.Shear.parity u) : Conflict F x z ∧ nib 7 x ^^^ nib 7 z = u := by
  have n : nib 7 x ^^^ nib 7 z = u := by
    rw [ez,nibXor,ey.2];bv_decide
  have h := ey.1
  unfold act stripe at h
  refine ⟨⟨mx,mz,ex,?_,?_,?_,by rw [n];exact pu⟩,n⟩
  · unfold act stripe at ex ⊢;bv_decide
  all_goals unfold nib; bv_decide

theorem singleConflicts33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    (hu : u ∈ ([1,2,4,8] : List Nib)) :
    ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = u := by
  obtain ⟨g,mg,h⟩ := singleEntries33 ok cap hu
  have l := allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)
  have r := allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)
  have v := allWires ok.1 mg (by simp [eqn] : val g ∈ eqn g)
  rcases h with ⟨q,t⟩|⟨q,t⟩
  · exact ⟨_,_,entryConflict r v t q rfl (eachBit hu).1⟩
  · exact ⟨_,_,entryConflict l v t q (BitVec.xor_comm ..) (eachBit hu).1⟩

/-- All eight odd differences are forced in the original circuit. -/
theorem oddConflicts33 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    (pu : TwoGap.Shear.parity u) :
    ∃ x y, Conflict F x y ∧ nib 7 x ^^^ nib 7 y = u := by
  have c : u ∈ ([1,2,4,8] : List Nib) ∨ u ∈ ([14,13,11,7] : List Nib) := by
    have d : ∀ v : Nib, TwoGap.Shear.parity v →
        v ∈ ([1,2,4,8] : List Nib) ∨ v ∈ ([14,13,11,7] : List Nib) := by native_decide
    exact d _ pu
  rcases c with a|a
  · exact singleConflicts33 ok cap a
  obtain ⟨g,mg,_,off,l,r,n⟩ := releases33 ok cap _ a
  have k : nib 7 g.1 ^^^ nib 7 g.2 = u := (nibXor ..).symm.trans n
  have mx := allWires ok.1 mg (by simp [eqn] : g.1 ∈ eqn g)
  have my := allWires ok.1 mg (by simp [eqn] : g.2 ∈ eqn g)
  refine ⟨_,_,⟨mx,my,l,r,?_,?_,k.symm ▸ pu⟩,k⟩
  all_goals unfold act val stripe at off; unfold nib; bv_decide
/-- At most 37 distinct active keys, including the eight active inputs. -/
theorem active37 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    {V : Word} (n : V.Nodup) (s : V ⊆ (base F).map key) (a : ∀ x ∈ V, act x) :
    V.length ≤ 37 := by
  let S : Word := [MC.unit 7,MC.unit 15,MC.unit 23,MC.unit 31,row 7,row 15,row 23,row 31]
  have check : S.all (fun w => decide ((w ∈ inputs ∨ w ∈ outputs) ∧ ¬act w ∧
      ¬Triple.quiet w)) := by unfold S; native_decide
  have table (y : Mask) (m : y ∈ S.map key) :
      y ∈ (base F).map key ∧ ¬act y := by
    obtain ⟨x,j,rfl⟩ := List.mem_map.mp m
    obtain ⟨v,h,q⟩ := of_decide_eq_true (List.all_eq_true.mp check _ j)
    have t : x ∈ wires F :=
      v.elim (fun u => List.mem_append_right _ u) (fun u => ok.2 _ u)
    rw [actKey]
    exact ⟨rootOfVisible ok t q,h⟩
  have d : (V ++ S.map key).Nodup := by
    refine List.nodup_append.mpr ⟨n,by unfold S; native_decide,?_⟩
    intro x m y t r
    exact (table y t).2 (r ▸ a _ m)
  have sub : V ++ S.map key ⊆ (base F).map key := by
    intro x m
    exact (List.mem_append.mp m).elim (fun u => s u) (fun u => (table _ u).1)
  have z := countExcess d sub
  rw [List.length_append,List.length_map,show S.length = 8 from rfl] at z
  change V.length + 8 + over F ≤
    ((F.filter charged).map val ++ inputs.filter (fun x => !Triple.quiet x)).length at z
  rw [List.length_append,List.length_map,
      show (inputs.filter (fun x => !Triple.quiet x)).length = 12 by native_decide] at z
  omega


open TwoGap (lowKey M)
private theorem splitCount {α : Type} (L : List α) (f : α → Bool) :
    (L.filter f).length + (L.filter fun x => !f x).length = L.length := by
  induction L with
  | nil => simp
  | cons x L ih =>
    cases hx : f x <;> simp [hx] <;> omega

private def shifts (A B : Word) : List Nib :=
  A.flatMap fun a => B.map fun b => nib 7 a ^^^ nib 7 b

private theorem shiftsSize (A B : Word) : (shifts A B).length = A.length * B.length := by
  induction A with
  | nil => simp [shifts]
  | cons a A ih =>
    unfold shifts at ih ⊢
    rw [List.flatMap_cons,List.length_append,List.length_map,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]

private theorem smallProduct {a b : Nat} (h : 0 < a+b) (k : a+b ≤ 5) :
    2 * (a*b) + 3 ≤ 3 * (a+b) := by
  have d : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨ a = 5 := by omega
  rcases d with rfl|rfl|rfl|rfl|rfl|rfl <;> omega

/-- In a low class of size at most five, twice the number of
    opposite-parity pairs is at most three times the duplicate count. -/
private theorem fibreCount (n : Nat) (V : Word) (len : V.length ≤ n) :
    ∃ (L : List (Nib × Nib)) (D : List Nib),
      (∀ x ∈ V, lowKey x ∈ L) ∧
      (∀ x ∈ V, ∀ y ∈ V, lowKey x = lowKey y → odd x → odd y = false →
        nib 7 x ^^^ nib 7 y ∈ D) ∧
      L.length ≤ V.length ∧
      (V.length ≤ L.length + 4 → 2*D.length + 3*L.length ≤ 3*V.length) := by
  induction n generalizing V with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero (by omega : V.length = 0)]
    exact ⟨[],[],by simp⟩
  | succ n ih =>
    cases V with
    | nil => exact ⟨[],[],by simp⟩
    | cons z T =>
      let V := z :: T
      let c := fun t => lowKey t == lowKey z
      let H := V.filter c
      let R := V.filter fun y => !c y
      let A := H.filter odd
      let B := H.filter fun y => !odd y
      have t : H.length + R.length = V.length := splitCount V c
      have q : A.length + B.length = H.length := splitCount H odd
      have p : 0 < H.length := List.length_pos_of_mem (a:=z) (by simp [H,V,c])
      change V.length ≤ n+1 at len
      obtain ⟨L,D,a,b,g,d⟩ := ih R (by omega)
      refine ⟨lowKey z::L,shifts A B ++ D,?_,?_,?_,?_⟩
      · intro x m
        by_cases k : lowKey x = lowKey z
        · exact List.mem_cons.mpr (.inl k)
        exact List.mem_cons.mpr (.inr (a x (List.mem_filter.mpr ⟨m,by simp [c,k]⟩)))
      · intro x m y j eq ox oy
        by_cases k : lowKey y = lowKey z
        · have ma : x ∈ A := List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨m,by simp [c,eq,k]⟩,ox⟩
          have mb : y ∈ B := List.mem_filter.mpr
            ⟨List.mem_filter.mpr ⟨j,by simp [c,k]⟩,by simp [oy]⟩
          exact List.mem_append_left _ (List.mem_flatMap.mpr
            ⟨_,ma,List.mem_map.mpr ⟨_,mb,rfl⟩⟩)
        exact List.mem_append_right _ (b x (List.mem_filter.mpr ⟨m,by simp [c,eq,k]⟩)
          y (List.mem_filter.mpr ⟨j,by simp [c,k]⟩) eq ox oy)
      · change L.length + 1 ≤ V.length
        omega
      change V.length ≤ L.length + 1 + 4 → _ ≤ 3*V.length
      intro l
      rw [List.length_append,List.length_cons,shiftsSize]
      have := smallProduct (a:=A.length) (b:=B.length) (by omega) (by omega)
      have := d (by omega)
      omega

private theorem uniqList (R : Word) :
    ∃ V : Word, V.Nodup ∧ V ⊆ R ∧ R ⊆ V := by
  induction R with
  | nil => exact ⟨[],by simp⟩
  | cons x R ih =>
    obtain ⟨V,n,s,t⟩ := ih
    by_cases k : x ∈ V
    · exact ⟨V,n,fun _ m => List.mem_cons_of_mem _ (s m),List.cons_subset.mpr ⟨k,t⟩⟩
    exact ⟨x::V,List.nodup_cons.mpr ⟨k,n⟩,List.cons_subset_cons _ s,List.cons_subset_cons _ t⟩

private theorem activeSupport (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F) :
    ∃ V : Word, V.length ≤ 37 ∧ (∀ x ∈ wires F, act x → key x ∈ V) := by
  obtain ⟨V,n,s,t⟩ := uniqList (((base F).map key).filter act)
  have len := active37 ok cap n (s.trans List.filter_sublist.subset) (fun _ j => (List.mem_filter.mp (s j)).2)
  refine ⟨V,len,?_⟩
  intro x m h
  exact t (List.mem_filter.mpr ⟨rootOfVisible ok m (by simp [Triple.quiet,h]),by rwa [actKey]⟩)

private theorem lowProj (x : Mask) : lowKey (key x) = lowKey x := by
  unfold lowKey nib key stripe
  apply Prod.ext <;> simp only <;> bv_decide

private theorem enoughShifts (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F)
    {V : Word} {D : List Nib}
    (all : ∀ x ∈ wires F, act x → key x ∈ V)
    (c : ∀ x ∈ V, ∀ y ∈ V, lowKey x = lowKey y → odd x → odd y = false →
        nib 7 x ^^^ nib 7 y ∈ D) : 8 ≤ D.length := by
  let U : List Nib := [1,2,4,7,8,11,13,14]
  have tab : U.all TwoGap.Shear.parity := by unfold U; native_decide
  have s : U ⊆ D := by
    intro u m
    obtain ⟨x,y,w,rfl⟩ := oddConflicts33 ok cap (List.all_eq_true.mp tab _ m)
    have l := all _ w.left w.ax
    have r := all _ w.right w.ay
    have lo : lowKey (key x) = lowKey (key y) := by
      rw [lowProj,lowProj]
      exact Prod.ext w.zero w.three
    have hi : nib 7 (key x) ^^^ nib 7 (key y) = nib 7 x ^^^ nib 7 y := by
      unfold nib key stripe
      bv_decide
    have d : (odd (key x) ∧ odd (key y) = false) ∨ (odd (key y) ∧ odd (key x) = false) := by
      rw [oddKey,oddKey]
      have k := w.different
      unfold odd TwoGap.Shear.parity
      unfold TwoGap.Shear.parity at k
      bv_decide
    rw [←hi]
    rcases d with ⟨a,b⟩|⟨a,b⟩
    · exact c _ l _ r lo a b
    rw [BitVec.xor_comm]
    exact c _ r _ l lo.symm a b
  exact subLen (xs:=U) (by unfold U;native_decide) (fun _ m => s m)

/-- Only 32 distinct low pairs can occur among all active wires. -/
theorem low32 (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F) :
    ∃ L : List (Nib × Nib), (∀ x ∈ wires F, act x → lowKey x ∈ L) ∧ L.length ≤ 32 := by
  obtain ⟨V,len,h⟩ := activeSupport ok cap
  obtain ⟨L,D,k,c,_,b⟩ := fibreCount 37 V len
  have := enoughShifts ok cap h c
  exact ⟨L,fun x m a => by rw [←lowProj x]; exact k _ (h _ m a),by omega⟩

private def both (v : Nib × Nib) := v.1 != 0 && v.2 != 0

private theorem pure24 (ok : Computes F) {L : List (Nib × Nib)}
    (h : ∀ x ∈ wires F, act x → lowKey x ∈ L) : 24 ≤ (L.filter (fun v => !both v)).length := by
  let S : Word :=
    inputs.filter act ++ primary (col 0) ++ primary (col 1) ++ primary (col 3) ++ primary (col 4)
  have test : S.all (fun v => decide ((v ∈ inputs ∨ v ∈ outputs) ∧ act v ∧ ¬both (lowKey v))) := by
    unfold S;native_decide
  have nd : (S.map lowKey).Nodup := by unfold S;native_decide
  have len : (S.map lowKey).length = 24 := by unfold S;native_decide
  rw [←len]
  refine subLen nd ?_
  intro t m
  obtain ⟨v,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,a,b⟩ := of_decide_eq_true (List.all_eq_true.mp test _ j)
  have w : v ∈ wires F := k.elim (fun z => List.mem_append_right _ z) (ok.2 _)
  exact List.mem_filter.mpr ⟨h _ w a,by simp [b]⟩

/-- Of the 32 low pairs, 24 are forced on the pure axes. The
    remaining at most eight contain every mixed low pair. -/
theorem mixedLowEight (ok : Computes F) (cap : (F.filter charged).length ≤ 33 + over F) :
    ∃ U : List (Nib × Nib), (M F 0 3).map (fun g => lowKey (val g)) ⊆ U ∧ U.length ≤ 8 := by
  obtain ⟨L,h,n⟩ := low32 ok cap
  have := pure24 ok h
  have := splitCount L both
  refine ⟨L.filter both,?_,by omega⟩
  intro t m
  obtain ⟨g,j,rfl⟩ := List.mem_map.mp m
  obtain ⟨k,a⟩ := List.mem_filter.mp j
  simp only [Bool.and_eq_true] at a
  have b := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp a.1.1).1).1
  have w := allWires ok.1 k (by simp [eqn] : val g ∈ eqn g)
  exact List.mem_filter.mpr ⟨h _ w b,Bool.and_eq_true_iff.mpr ⟨a.1.2,a.2⟩⟩

end
end MC.Cut.Strip.Fold.Triad.Exterior
