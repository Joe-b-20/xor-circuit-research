import SupplyTen
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 28000000
set_option maxRecDepth 30000

variable {A B : Board} {J : Word} {E : List Gate} {L : List V} {t : V}

def spansHigh (L : List V) := 25 ∈ subspace L ∧ 51 ∈ subspace L ∧ 102 ∈ subspace L

theorem getTwist (hi : L.length ≤ 3) (k : (t &&& 15) = 0) (s : spansHigh (t::L)) :
    ∃ a b c, [a,b,c] ⊆ L ∧ twisted t a b c := by
  match L with
  | [] | [_] | [_,_] =>
    simp only [spansHigh,subspace,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,V] at *
    bv_decide
  | [a,b,c] =>
    have z : (twisted t a b c || twisted t a c b || twisted t b a c || twisted t b c a ||
        twisted t c a b || twisted t c b a) = true := by
      simp only [twisted,twist,Twelve.diag,spansHigh,subspace,List.map_cons,List.map_nil,
        List.cons_append,List.nil_append,List.mem_cons,List.not_mem_nil,V] at *
      bv_decide (config := {timeout := 120})
    simp only [Bool.or_eq_true] at z
    rcases z with ((((e|e)|e)|e)|e)|e <;> exact ⟨_,_,_,by simp,e⟩
  | _::_::_::_::_ => simp at hi

theorem sort3 (a b c : V) : ∃ x y z : V, x ≤ y ∧ y ≤ z ∧
    [x,y,z] ⊆ [a,b,c] ∧ [a,b,c] ⊆ [x,y,z] := by
  have h : (a ≤ b ∧ b ≤ c) ∨ (a ≤ c ∧ c ≤ b) ∨ (b ≤ a ∧ a ≤ c) ∨
      (b ≤ c ∧ c ≤ a) ∨ (c ≤ a ∧ a ≤ b) ∨ (c ≤ b ∧ b ≤ a) := by unfold V at *;bv_decide
  rcases h with h|h|h|h|h|h <;> exact ⟨_,_,_,h.1,h.2,by simp,by simp⟩

theorem padTen {I R : List V} {f : V → T} (k : Clock I L f) (n : L.length ≤ 10)
    (e : R.Nodup) (d : R.length = 7) (m : R ⊆ L) (u : 30 ∈ R) :
    ∃ x y z : V, x ≤ y ∧ y ≤ z ∧ L ⊆ R ++ [x,y,z] ∧ works I ((R ++ [x,y,z]).map (ticked f)) := by
  let H := L.filter fun x => !R.contains x
  have len : H.length ≤ 3 := by have := partition e k.nd m;unfold H;omega
  have a : ∃ x y z : V, H ⊆ [x,y,z] ∧ [x,y,z] ⊆ L := by
    have l : H ⊆ L := fun _ v => (List.mem_filter.mp v).1
    have h := m u
    generalize H = S at len l ⊢
    match S with
    | [] => exact ⟨30,30,30,List.nil_subset _,by simpa using h⟩
    | [x] => exact ⟨x,x,x,by simp,by simpa using l⟩
    | [x,y] => exact ⟨x,y,y,by simp,by simpa using l⟩
    | [x,y,z] => exact ⟨x,y,z,List.Subset.refl _,l⟩
    | _::_::_::_::_ => simp at len
  obtain ⟨a,b,c,w,s⟩ := a
  obtain ⟨x,y,z,h,g,j,l⟩ := sort3 a b c
  have back : L ⊆ R ++ [x,y,z] := by
    intro v t
    by_cases f : v ∈ R
    · exact List.mem_append.mpr (.inl f)
    exact List.mem_append.mpr (.inr (l (w (List.mem_filter.mpr ⟨t,by simp [f]⟩))))
  refine ⟨x,y,z,h,g,back,encode k _ (fun _ t => List.mem_map_of_mem (back t)) ?_⟩
  intro v q
  obtain ⟨u,p,rfl⟩ := List.mem_map.mp q
  exact ⟨List.mem_append.mp p |>.elim (fun a => m a) (fun a => s (j a)),rfl⟩

def shifted (t : V) (A : Board) : Prop :=
  down (pull A 3) = 30 ∧ down (pull A 11) = 61 ∧ down (pull A 19) = 107 ∧
  down (pull A 27) = 71 ∧ down (pull A 2) = 9 ∧ down (pull A 10) = 3 ∧
  down (pull A 18) = 6 ∧ (t &&& 15) = 0 ∧
  (down (pull A 7) = 25 ∨ down (pull A 7) = t ^^^ 25) ∧
  (down (pull A 15) = 51 ∨ down (pull A 15) = t ^^^ 51) ∧
  (down (pull A 23) = 102 ∨ down (pull A 23) = t ^^^ 102)

theorem roomTen (f : Factor J (side A) A B E) (nd : (primary B).Nodup)
    (z : shifted t A) (init : (side A).map down ⊆ wide)
    (pure : ∀ x ∈ primary B, Pure x)
    (single : ∀ i ∈ [3,11,19,27], ∀ x ∈ J, x.getLsbD i → x = unit i)
    (hi : (labelsAt B 7).length ≤ 3) (lo : (labelsAt B 2).length ≤ 3) :
    21 ≤ E.length + B.length := by
  unfold shifted at z
  simp only [f.mat] at z
  obtain ⟨u,v,x,y,d,e,g,h,l,m,n⟩ := z
  have part (j : Nat) (i : Nat) (b : i ∈ List.range 4) : down (pull B (j+8*i)) ∈ subspace (labelsAt B j) := atBit b
  have l1 : 9 ∈ subspace (labelsAt B 2) := d ▸ part 2 0 (by decide)
  have l2 : 3 ∈ subspace (labelsAt B 2) := e ▸ part 2 1 (by decide)
  have l3 : 6 ∈ subspace (labelsAt B 2) := g ▸ part 2 2 (by decide)
  obtain ⟨p,q,r,low,s⟩ := subsetSpan lo (.inl ⟨l1,l2,l3⟩)
  rw [if_pos l1] at s
  have lift (u a : V) (f : u ∈ subspace (labelsAt B 7)) (b : u = a ∨ u = t ^^^ a) :
      a ∈ subspace (t::labelsAt B 7) := by
    rw [subspace]
    rcases b with rfl|b
    · exact List.mem_append.mpr (.inl f)
    exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,f,by rw [b];bv_decide⟩))
  obtain ⟨a,b,c,high,tw⟩ := getTwist hi h ⟨lift _ _ (part 7 0 (by decide)) l,
      lift _ _ (part 7 1 (by decide)) m,lift _ _ (part 7 2 (by decide)) n⟩
  let R : List V := [30,61,107,71,p,q,r]
  have each (i : Nat) (b : i ∈ [3,11,19,27]) (z : V) (t : down (pull B i) = z) (nz : z ≠ 0) :
      z ∈ (side B).map down := t ▸ atSingle nd (fun l => nz (t.symm.trans l))
        (fun _ m => single i b _ (f.src m))
  have inc (j) : labelsAt B j ⊆ (side B).map down := by
    intro x r;obtain ⟨p,m,rfl⟩ := List.mem_map.mp r
    exact List.mem_map_of_mem (List.mem_map_of_mem (List.mem_filter.mp m).1)
  have sub : R ⊆ (side B).map down := List.cons_subset.mpr
    ⟨each _ (by decide) _ u (by decide),List.cons_subset.mpr
    ⟨each _ (by decide) _ v (by decide),List.cons_subset.mpr
    ⟨each _ (by decide) _ x (by decide),List.cons_subset.mpr
    ⟨each _ (by decide) _ y (by decide),low.trans (inc 2)⟩⟩⟩⟩
  have stuff : R.Nodup ∧ (∀ x ∈ R, x ∉ wide) ∧ [a,b,c].Nodup ∧
      ∀ x ∈ [a,b,c], x ∉ wide := by
    simp only [R,List.forall_mem_cons]
    simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,
      List.not_mem_nil,wide,twisted,twist,ok3,lower,Twelve.diag,V] at *
    bv_decide
  have len : 10 ≤ B.length := by
    have d := subLen stuff.2.2.1 high
    have vv := subLen (show [p,q,r].Nodup by
      simp only [List.nodup_cons,List.nodup_nil,List.mem_cons,List.not_mem_nil,ok3,lower,V] at s ⊢;bv_decide) low
    have pos : 4 ≤ (labelsAt B 3).length := by
      have w : ∀ i ∈ [3,11,19,27], ∃ a, (unit i,a) ∈ B := by
        intro i j
        have nz : down (pull B i) ≠ 0 := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at j
          rcases j with rfl|rfl|rfl|rfl <;> simp [u,v,x,y]
        have u1 : ∃ t ∈ B, t.1.getLsbD i := by
          apply Classical.byContradiction;intro m
          have : pull B i = 0 := by
            clear nz
            suffices ∀ C : Board, (¬∃ t ∈ C, t.1.getLsbD i) → pull C i = 0 from this _ m
            intro C
            induction C with
            | nil => exact fun _ => rfl
            | cons w C ih =>
              intro n
              have b : ¬w.1.getLsbD i := fun h => n ⟨_,List.mem_cons_self,h⟩
              change (if w.1.getLsbD i then w.2 else 0) ^^^ pull C i = 0
              rw [if_neg b,ih (by rintro ⟨_,a,h⟩;exact n ⟨_,List.mem_cons_of_mem _ a,h⟩)];rfl
          exact nz (by rw [this];rfl)
        obtain ⟨⟨q,z⟩,r,y⟩ := u1
        have h1 : q = unit i := single _ j _ (f.src (List.mem_map_of_mem (f:=Prod.fst) r)) y
        exact ⟨z,by rw [←h1];exact r⟩
      have b : ([3,11,19,27].map unit) ⊆ primary (B.filter fun w => nib 3 w.1 != 0) := by
        intro a j
        obtain ⟨i,m,rfl⟩ := List.mem_map.mp j
        obtain ⟨v,z⟩ := w _ m
        exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨z,
          (show ∀ i ∈ [3,11,19,27], nib 3 (unit i) != 0 by native_decide) _ m⟩,rfl⟩
      have k := subLen (show ([3,11,19,27].map unit).Nodup by native_decide) b
      simpa only [primary,labelsAt,List.length_map,List.length_cons,List.length_nil] using k
    have sz := sparse (j:=3) (by decide) (B:=B) (by exact pure)
    simp only [uses,lanes,show Cut.extra 3 by decide,if_true,show prev 3 = 2 by decide,
      List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,tile,labelsAt,List.length_map,List.length_cons,List.length_nil] at sz d vv pos
    omega
  apply Nat.le_of_not_gt;intro sm
  obtain ⟨L,tm,clk,size,all⟩ := time f.run (by omega) init
  have known (v) (m : v ∈ (side B).map down) (n : v ∉ wide) : v ∈ L := by
    obtain ⟨z,d,rfl⟩ := List.mem_map.mp m
    exact (all _ (f.out d)).resolve_right n
  obtain ⟨x1,x2,x3,xy,yz,haveAll,sol⟩ := padTen clk (by omega) stuff.1 rfl
    (fun _ m => known _ (sub m) (stuff.2.1 _ m)) List.mem_cons_self
  exact noTen _ _ _ _ _ _ _ _ _ _ (tm 30) (tm 61) (tm 107) (tm 71)
    (tm p) (tm q) (tm r) (tm x1) (tm x2) (tm x3) s tw xy yz
    (fun _ m => haveAll (known _ (inc 7 (high m)) (stuff.2.2.2 _ m))) sol
end MC.Cut.Strip.Supply
