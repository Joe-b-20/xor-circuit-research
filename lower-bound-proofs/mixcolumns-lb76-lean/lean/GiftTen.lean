import QuietTranspose

/-!
One additional input for the four outputs of a short window.

Use forward coordinate 0 for a fresh variable standing for the extra wire.
Reverse accumulation gives this variable a four-bit label d. At each of
the eight actual input coordinates the reverse label must be its ordinary
column, possibly toggled by d. For each choice, charge one per nonzero
column and one per distinct nonunit label. In the close cases d itself
requires an additional intermediate, because no two of the available
labels or input wires XOR to d.
-/

namespace MC.GiftTen
open QuietTranspose
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def WF (p : Mask) : List Gate → Prop
  | [] => True
  | g :: gs => g.1 ∈ p :: wires gs ∧ g.2 ∈ p :: wires gs ∧ WF p gs

variable {p : Mask} {G U : List Gate} {j : Nat}

private def keep (x : Mask) := x &&& 0x7e7e7e7e
private def decode (p z : Mask) := keep (z ^^^ (if z.getLsbD 0 then p else 0))
private def rep (p x z : Mask) := decode p z = keep x

private theorem liftCircuit (w : WF p G) :
    ∃ U, wellFormed U ∧ U.length = G.length ∧
      ∀ x ∈ p :: wires G, ∃ z ∈ wires U, rep p x z := by
  induction G with
  | nil =>
    refine ⟨[],rfl,rfl,?_⟩
    intro x hx
    rcases List.mem_cons.mp hx with e|h
    · subst x
      exact ⟨1,by native_decide,by unfold rep decode keep;bv_decide⟩
    change x ∈ inputs at h
    by_cases b : x.getLsbD 0
    · have a := List.all_eq_true.mp (show inputs.all (fun y => !y.getLsbD 0 || y == 1) by native_decide) x h
      have a : x = 1 := by rw [b] at a;simpa using a
      subst x
      exact ⟨0x80000000,by native_decide,by unfold rep decode keep;bv_decide⟩
    exact ⟨x,h,by unfold rep decode;rw [if_neg b];simp⟩
  | cons g G ih =>
    unfold WF at w
    obtain ⟨l,r,w⟩ := w
    obtain ⟨V,f,k,a⟩ := ih w
    obtain ⟨x,b,c⟩ := a _ l
    obtain ⟨y,d,e⟩ := a _ r
    refine ⟨(x,y)::V,wf_cons.mpr ⟨⟨b,d⟩,f⟩,by simp [k],?_⟩
    intro z h
    by_cases t : z = val g
    · subst z
      refine ⟨_,List.mem_cons_self,?_⟩
      unfold rep decode keep at c e ⊢
      simp only [val]
      bv_decide
    obtain ⟨q,u,v⟩ := a z (by simp only [wires_cons,List.mem_cons] at h ⊢;grind)
    exact ⟨q,List.mem_cons_of_mem _ u,v⟩

private theorem subLen {α : Type} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup)
    (sub : ∀ x ∈ xs, x ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have hx := sub _ List.mem_cons_self
    have he := ih (ys := ys.erase x) nd (by
      intro y hy
      have ne : y ≠ x := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.mem_cons_of_mem x hy)))
    rw [List.length_erase_of_mem hx] at he
    have pos := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

private def live (L : List Mask) := L.filter (· != 0)
private def paid (L : List Mask) :=
  ((List.range 16).map (BitVec.ofNat 32)).filter fun x =>
    (live L).contains x && !(inputs.contains x)
private def blocked (d : Mask) (L : List Mask) : Bool :=
  (paid L).contains d && (paid L ++ inputs).all fun x => !((paid L ++ inputs).contains (d ^^^ x))
private def cols (d : Mask) (a b c e f g h i : Bool) : List Mask :=
  [d,9 ^^^ (if a then d else 0),3 ^^^ (if b then d else 0),
    6 ^^^ (if c then d else 0),12 ^^^ (if e then d else 0),
    14 ^^^ (if f then d else 0),13 ^^^ (if g then d else 0),
    11 ^^^ (if h then d else 0),7 ^^^ (if i then d else 0)]

private def fee (d : Mask) (L : List Mask) :=
  (live L).length + (paid L).length + (if blocked d L then 1 else 0)

private theorem cert : ∀ d : BitVec 4, ∀ a b c e f g h i : Bool,
    13 ≤ fee (d.setWidth 32) (cols (d.setWidth 32) a b c e f g h i) := by
  native_decide

private theorem noGift : ∀ d : BitVec 4,
    16 ≤ fee (d.setWidth 32) (cols (d.setWidth 32) false false false false false false false false) := by
  native_decide

private theorem parents {g : Gate} (wf : wellFormed U) (m : g ∈ U) :
    g.1 ∈ wires U ∧ g.2 ∈ wires U := by
  induction U with
  | nil => contradiction
  | cons h U ih =>
    obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
    have e : g.1 ∈ wires U ∧ g.2 ∈ wires U := by
      rcases List.mem_cons.mp m with t|t
      · rw [t]; exact ⟨l,r⟩
      exact ih w t
    exact ⟨List.mem_cons_of_mem _ e.1,List.mem_cons_of_mem _ e.2⟩

private theorem pay {L : List Mask} {d : Mask} (wf : wellFormed U) (s : live L ⊆ wires U) :
    fee d L ≤ (live L).length + U.length := by
  have nd : (paid L).Nodup :=
    (show ((List.range 16).map (BitVec.ofNat 32)).Nodup by native_decide).filter _
  have sub : paid L ⊆ U.map val := by
    intro x h
    have b := Bool.and_eq_true_iff.mp (List.mem_filter.mp h).2
    exact (List.mem_append.mp (s (List.contains_iff_mem.mp b.1))).resolve_right
      (by simpa using b.2)
  have n := subLen nd (ys:=U.map val) (fun _ h => sub h)
  rw [List.length_map] at n
  unfold fee
  split
  · rename_i h
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨g,m,q⟩ := List.mem_map.mp (sub (List.contains_iff_mem.mp a))
    obtain ⟨x,y⟩ := parents wf m
    have outside : ∃ z ∈ U.map val, z ∉ paid L := by
      apply Classical.byContradiction;intro z
      have ss : wires U ⊆ paid L ++ inputs := by
        intro v k
        rcases List.mem_append.mp k with a|a
        · exact List.mem_append.mpr (.inl (Classical.byContradiction fun t => z ⟨v,a,t⟩))
        exact List.mem_append.mpr (.inr a)
      have bad := List.all_eq_true.mp b _ (ss x)
      have t : d ^^^ g.1 = g.2 := by rw [←q];unfold val;bv_decide
      rw [t,List.contains_iff_mem.mpr (ss y)] at bad
      contradiction
    obtain ⟨z,k,c⟩ := outside
    have t := subLen (List.nodup_cons.mpr ⟨c,nd⟩) (ys:=U.map val) (by
      intro v j
      rcases List.mem_cons.mp j with a|a
      · rw [a];exact k
      exact sub a)
    rw [List.length_map,List.length_cons] at t
    omega
  omega

private theorem price (R : Requests) (J : List Nat) (d : Mask)
    (wf : wellFormed G) (sub : R.map Prod.fst ⊆ wires G)
    (units : R.map Prod.snd ⊆ inputs) (nd : J.Nodup) (range : ∀ j ∈ J, j < 32) :
    fee d (J.map (fun j => read j R)) ≤ G.length + R.length := by
  let K := J.filter (fun j => read j R != 0)
  obtain ⟨U,u,m,b⟩ := transpose (J:=K) wf sub units (nd.filter _)
    (fun j h => range j (List.mem_filter.mp h).1) (fun _ h => bne_iff_ne.mp (List.mem_filter.mp h).2)
  have a : live (J.map (fun j => read j R)) = K.map (fun j => read j R) :=
    List.filter_map
  apply Nat.le_trans (pay (d:=d) (L:=J.map (fun j => read j R)) u ?_)
  · rw [a,List.length_map]; omega
  rw [a]
  intro x h
  obtain ⟨j,q,rfl⟩ := List.mem_map.mp h
  exact m j q

private def indices (j : Nat) :=
  [j-1,8+j-1,16+j-1,24+j-1,j,8+j,16+j,24+j]
private def query (a b c d : Mask) : Requests := [(a,1),(b,2),(c,4),(d,8)]
private def usual (j : Nat) :=
  query (row j) (row (8+j)) (row (16+j)) (row (24+j))

private theorem coord {x z : Mask} {k : Nat} (h : rep p x z) (e : (0x7e7e7e7e#32).getLsbD k) :
    z.getLsbD k = (x.getLsbD k ^^ (z.getLsbD 0 && p.getLsbD k)) := by
  unfold rep decode keep at h
  have t := congrArg (fun m => BitVec.getLsbD m k) h
  cases b : z.getLsbD 0 <;> rw [b] at t <;> simp [BitVec.getLsbD_and,BitVec.getLsbD_xor,e] at t ⊢
  · exact t
  rw [←t]; cases p.getLsbD k <;> simp

private theorem readExpr (k : Nat) (a b c d : Mask) :
    read k (query a b c d) =
      (if a.getLsbD k then 1 else 0) ^^^ ((if b.getLsbD k then 2 else 0) ^^^
      ((if c.getLsbD k then 4 else 0) ^^^ ((if d.getLsbD k then 8 else 0) ^^^ 0))) := rfl

private theorem transform {a b c d : Mask}
    (ha : rep p (row j) a) (hb : rep p (row (8+j)) b)
    (hc : rep p (row (16+j)) c) (hd : rep p (row (24+j)) d)
    (k : Nat) (e : (0x7e7e7e7e#32).getLsbD k) :
    read k (query a b c d) = read k (usual j) ^^^
      (if p.getLsbD k then read 0 (query a b c d) else 0) := by
  simp only [usual,readExpr]
  rw [coord ha e,coord hb e,coord hc e,coord hd e]
  bv_decide

private theorem calculate (b : j ∈ [2,5,6]) (w : WF p G)
    (req : [row j, row (8+j), row (16+j), row (24+j)] ⊆ p :: wires G) :
    ∃ u : BitVec 4, fee (u.setWidth 32)
      (cols (u.setWidth 32) (p.getLsbD (j-1)) (p.getLsbD (8+j-1))
        (p.getLsbD (16+j-1)) (p.getLsbD (24+j-1))
        (p.getLsbD j) (p.getLsbD (8+j)) (p.getLsbD (16+j)) (p.getLsbD (24+j))) ≤ G.length + 4 := by
  obtain ⟨V,wf,eq,h⟩ := liftCircuit w
  obtain ⟨a,ma,ha⟩ := h _ (req (by simp : row j ∈ _))
  obtain ⟨z,mz,hz⟩ := h _ (req (by simp : row (8+j) ∈ _))
  obtain ⟨c,mc,hc⟩ := h _ (req (by simp : row (16+j) ∈ _))
  obtain ⟨d,md,hd⟩ := h _ (req (by simp : row (24+j) ∈ _))
  let R := query a z c d
  let D := read 0 R
  have small : (D.setWidth 4).setWidth 32 = D := by
    simp only [D,R,readExpr]
    bv_decide
  refine ⟨D.setWidth 4,?_⟩
  rw [small]
  have tab := (show ∀ t ∈ [2,5,6], (0 :: indices t).Nodup ∧
        (∀ k ∈ 0 :: indices t, k < 32) ∧ (∀ k ∈ indices t, (0x7e7e7e7e#32).getLsbD k) ∧
        (indices t).map (fun k => read k (usual t)) = [9,3,6,12,14,13,11,7] by
      native_decide) j b
  obtain ⟨nd,rg,bits,base⟩ := tab
  have cost := price R (0 :: indices j) D wf (by simp [R,query,ma,mz,mc,md])
    (show [1,2,4,8] ⊆ inputs by native_decide) nd rg
  rw [eq, show R.length = 4 by rfl] at cost
  apply Nat.le_trans _ cost
  have same : (indices j).map (fun k => read k R) =
      ((indices j).zip ((indices j).map (fun k => read k (usual j)))).map
        (fun v => v.2 ^^^ (if p.getLsbD v.1 then D else 0)) := by
    generalize indices j = J at bits ⊢
    induction J with
    | nil => rfl
    | cons i J ih =>
      simp only [List.map_cons,List.zip_cons_cons]
      rw [show read i R = _ from transform ha hz hc hd i (bits i List.mem_cons_self),
        ih (fun k m => bits k (List.mem_cons_of_mem _ m))]
  rw [List.map_cons,same,base]
  exact Nat.le_refl _

/-- Arbitrary extra initial wire, free of charge. -/
theorem nine (b : j ∈ [2,5,6]) (wf : WF p G)
    (req : [row j, row (8+j), row (16+j), row (24+j)] ⊆ p :: wires G) :
    9 ≤ G.length := by
  obtain ⟨u,h⟩ := calculate b wf req
  have := Nat.le_trans (cert u _ _ _ _ _ _ _ _) h
  omega

/-- With just the ordinary inputs, the four outputs cost at least twelve. -/
theorem twelve (b : j ∈ [2,5,6]) (wf : wellFormed G)
    (req : [row j, row (8+j), row (16+j), row (24+j)] ⊆ wires G) :
    12 ≤ G.length := by
  have w : WF 0 G := by
    clear req
    induction G with
    | nil => trivial
    | cons g G ih =>
      obtain ⟨⟨l,r⟩,w⟩ := wf_cons.mp wf
      exact ⟨List.mem_cons_of_mem _ l,List.mem_cons_of_mem _ r,ih w⟩
  obtain ⟨u,h⟩ := calculate b w (fun _ m => List.mem_cons_of_mem _ (req m))
  simp at h
  have := Nat.le_trans (noGift u) h
  omega

#print axioms nine
#print axioms twelve
end MC.GiftTen
