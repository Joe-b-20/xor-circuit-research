import SupplyOrder
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {A B : Board} {L : List V} {j i : Nat}
def subspace : List V → List V
  | [] => [0]
  | x::l => let s := subspace l; s ++ s.map (x ^^^ ·)
theorem subsetSpan (h : L.length ≤ 3)
    (m : (9 ∈ subspace L ∧ 3 ∈ subspace L ∧ 6 ∈ subspace L) ∨
         (25 ∈ subspace L ∧ 51 ∈ subspace L ∧ 102 ∈ subspace L)) :
    ∃ a b c, [a,b,c] ⊆ L ∧ ok3 (if 9 ∈ subspace L then lower else Twelve.diag) a b c := by
  let S := L ++ List.replicate (3-L.length) (0:V)
  have d : S.length = 3 := by simp [S];omega
  have b : subspace L ⊆ subspace S := by
    suffices ∀ W : List V, subspace L ⊆ subspace (L ++ W) from this _
    clear h m d S
    intro W
    induction L with
    | nil =>
      simp only [List.nil_append,subspace]
      intro x u; rw [List.mem_singleton.mp u]
      induction W with
      | nil => simp [subspace]
      | cons a l ih => exact List.mem_append.mpr (.inl ih)
    | cons a l ih =>
      intro y u
      rcases List.mem_append.mp u with x|x
      · exact List.mem_append.mpr (.inl (ih x))
      exact List.mem_append.mpr (.inr (List.map_subset _ ih x))
  obtain ⟨a,b',c,r⟩ : ∃ a b c, S = [a,b,c] := by
    match S with
    | [a,b,c] => exact ⟨a,b,c,rfl⟩
    | [] | [_] | [_,_] | _::_::_::_::_ => simp at d
  have back : ∀ v ∈ [a,b',c], v ≠ 0 → v ∈ L := by
    rw [←r]
    intro v u w
    exact (List.mem_append.mp u).resolve_right fun e => w (List.mem_replicate.mp e).2
  rw [r] at b
  let f := if 9 ∈ subspace L then lower else Twelve.diag
  have facts (a b c : V) :
      (9 ∈ subspace [a,b,c] → 3 ∈ subspace [a,b,c] → 6 ∈ subspace [a,b,c] →
       ok3 lower a b c || ok3 lower a c b || ok3 lower b a c || ok3 lower b c a ||
       ok3 lower c a b || ok3 lower c b a) ∧
      (25 ∈ subspace [a,b,c] → 51 ∈ subspace [a,b,c] → 102 ∈ subspace [a,b,c] →
       9 ∉ subspace [a,b,c] ∧ (ok3 Twelve.diag a b c || ok3 Twelve.diag a c b ||
       ok3 Twelve.diag b a c || ok3 Twelve.diag b c a || ok3 Twelve.diag c a b ||
       ok3 Twelve.diag c b a) = true) := by
    simp only [subspace,List.map_cons,List.map_nil,List.cons_append,List.nil_append,
      List.mem_cons,List.not_mem_nil,ok3,Twelve.diag,lower,V]
    bv_decide
  have s : (ok3 f a b' c || ok3 f a c b' || ok3 f b' a c || ok3 f b' c a ||
       ok3 f c a b' || ok3 f c b' a) = true := by
    rcases m with ⟨u,v,w⟩|⟨u,v,w⟩
    · simp only [f,if_pos u];exact (facts a b' c).1 (b u) (b v) (b w)
    have z := (facts a b' c).2 (b u) (b v) (b w)
    simp only [f,if_neg (fun i => z.1 (b i))];exact z.2
  have take (x y z : V) (t : [x,y,z] ⊆ [a,b',c]) (i : ok3 f x y z) :
      ∃ x y z, [x,y,z] ⊆ L ∧ ok3 f x y z := by
    have p : f 0 = false := by unfold f;split <;> decide
    simp only [ok3,Bool.and_eq_true] at i
    refine ⟨x,y,z,?_,by simpa only [ok3,Bool.and_eq_true]⟩
    intro v q
    apply back v (t q)
    rcases List.mem_cons.mp q with rfl|q
    · exact fun e => by rw [e,p] at i;simp at i
    rcases List.mem_cons.mp q with rfl|q
    · exact fun e => by rw [e,p] at i;simp at i
    have e := List.mem_singleton.mp q
    exact fun l => by rw [← e,l,p] at i;simp at i
  simp only [Bool.or_eq_true] at s
  rcases s with ((((a1|a1)|a1)|a1)|a1)|a1 <;> apply take _ _ _ _ a1 <;> simp

def labelsAt (B : Board) (j : Nat) : List V :=
  (B.filter (fun p => nib j p.1 != 0)).map fun p => down p.2

theorem atBit (u : i ∈ List.range 4) :
    down (pull B (j+8*i)) ∈ subspace (labelsAt B j) := by
  induction B with
  | nil => exact List.mem_cons_self
  | cons p B ih =>
    change down ((if p.1.getLsbD (j+8*i) then p.2 else 0) ^^^ pull B _) ∈ _
    rw [← Right.toBit p.1 u,lin]
    unfold labelsAt
    rw [List.filter_cons];split
    · rw [List.map_cons,subspace]
      split
      · exact List.mem_append.mpr (.inr (List.mem_map_of_mem ih))
      rw [show down 0 = 0#7 by rfl,BitVec.zero_xor]
      exact List.mem_append.mpr (.inl ih)
    next h =>
      rw [show nib j p.1 = 0 by simpa using h]
      simpa [down,labelsAt] using ih

theorem atSingle (nd : (primary B).Nodup) (v : down (pull B i) ≠ 0)
    (uni : ∀ x ∈ primary B, x.getLsbD i → x = unit i) :
    down (pull B i) ∈ (side B).map down := by
  have one : (B.filter (fun p => p.1.getLsbD i)).length ≤ 1 := by
    let S := (B.filter (fun p => p.1.getLsbD i))
    have m : (primary S).Nodup := ((show S.Sublist B from List.filter_sublist).map Prod.fst).nodup nd
    have k : primary S ⊆ [unit i] := by
      intro x h
      obtain ⟨p,d,rfl⟩ := List.mem_map.mp h
      obtain ⟨u,v⟩ := List.mem_filter.mp d
      exact List.mem_singleton.mpr (uni _ (List.mem_map_of_mem u) v)
    simpa [primary,S] using subLen m k
  have a : pull B i = ((B.filter fun p => p.1.getLsbD i).map Prod.snd).foldr (· ^^^ ·) 0 := by
    clear nd v uni one
    induction B with
    | nil => rfl
    | cons p B ih =>
      change ((if p.1.getLsbD i then p.2 else 0) ^^^ pull B _) = _
      rw [List.filter_cons,ih];split <;> simp_all
  rw [a] at v ⊢
  have k : (B.filter (fun p => p.1.getLsbD i)).map Prod.snd ⊆ side B :=
    List.map_subset _ (fun _ m => (List.mem_filter.mp m).1)
  have h := List.length_map (f:=Prod.snd) (as:=B.filter fun p => p.1.getLsbD i)
  generalize (B.filter fun p => p.1.getLsbD i).map Prod.snd = S at v k h ⊢
  match S with
  | [] => exact (v rfl).elim
  | [x] => simp only [List.foldr_cons,List.foldr_nil,show x ^^^ (0:Mask) = x by bv_decide];exact List.mem_map_of_mem (k List.mem_cons_self)
  | _::_::_ => simp at h;omega
end MC.Cut.Strip.Supply
