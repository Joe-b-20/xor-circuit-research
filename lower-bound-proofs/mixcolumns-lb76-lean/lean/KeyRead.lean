import KeyAncestry
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open Core.Trim TwoHoles
variable {K : Mask}

/-- A nonzero incidence is supported on a location of one of the tokens. -/
private theorem hitKey (h : ∀ a ∈ T, key a.2 = K) (n : hit x T ≠ 0) : key x = K := by
  obtain ⟨a,m,rfl⟩ := List.mem_map.mp (hitExists n)
  exact h a m

/-- A merge step never changes the key of the live tokens. -/
private theorem moveKey (h : ∀ a ∈ T, key a.2 = K) (e : key x = key y) :
    ∀ a ∈ moved x y T, key a.2 = K := by
  have z : ∀ a ∈ rest x T, key a.2 = K := fun a m => h a (List.mem_filter.mp m).1
  unfold moved
  split
  · exact z
  rename_i n
  intro a v
  rcases List.mem_cons.mp v with rfl|m
  · exact e.symm.trans (hitKey h n)
  exact z _ m

/-- Track which key supplies every nonzero coordinate read, through arbitrary
shared paths and all cancellations. A zero token costs no incidence. -/
private theorem traceAtKey (cl : I ⊆ F.filter incoming)
    (loc : ∀ a ∈ T, key a.2 = K) (f : forest R I)
    (w : supported T (I.map val ++ R)) (b : balanced T) (st : State T U) :
    ∃ (L D : List (Nib × Mask)) (V : List Nib), L.map Prod.snd = I.map edge ∧
      (∀ i, TwoHoles.reads (atBit L i) ≠ 0 → entryBit F K i) ∧
      supported D R ∧ balanced D ∧
      (∀ k, single k → subsum (L++D) k = subsum T k) ∧ U ⊆ V ∧ State D V ∧ recorded L V := by
  induction I generalizing T U with
  | nil =>
    exact ⟨[],T,U,rfl,fun _ h => (h rfl).elim,w,b,fun _ _ => rfl,
      List.Subset.refl _,st,fun _ m => (List.not_mem_nil m).elim⟩
  | cons g G ih =>
    obtain ⟨e,a,c,f'⟩ := f
    obtain ⟨m,n⟩ := List.cons_subset.mp cl
    obtain ⟨V,r0,j,hs⟩ := nextState (val g) (tail g) st
    obtain ⟨L,D,W,d,z,t,v,s,sub,u,l⟩ := ih n (moveKey loc e) f'
      (shrink (val g) (tail g) w (.inr c)) (moveBal b e) hs
    refine ⟨(hit (val g) T,edge g)::L,D,W,?_,?_,t,v,?_,List.Subset.trans r0 sub,u,?_⟩
    · simp only [List.map_cons,d]
    · intro i r
      rw [readHead] at r
      by_cases zero : TwoHoles.reads (atBit L i) = 0
      · rw [zero,zerosR] at r
        split at r
        · exact ⟨g,m,hitKey loc r,by assumption⟩
        exact (r rfl).elim
      exact z i zero
    · intro k o
      rw [List.cons_append,subsum_cons,s k o,moveSub o (val g) (tail g) T,a]
    · exact recordCons (sub j) l

/-- Each requested row can choose any exit at key K. Other exits may
carry arbitrary keys. Given exact reads and one effective
root displacement, all eight coordinates have to enter at K. -/
theorem allBitsFromRowsOf (p : Valid F)
    (rows : ∀ x ∈ primary (col 2), ∃ g ∈ exits2 F, val g = x ∧ key g.1 = K)
    (readsMem : ∀ L : List (Nib × Mask), L.map Prod.snd = labels F →
      ∀ i ∈ axes8, TwoHoles.reads (atBit L i) ∈ L.map Prod.fst)
    (n : effective F = 1) (i : Nat) (mi : i ∈ axes8) : entryBit F K i := by
  obtain ⟨a,ma,ea,ka⟩ := rows (row 2) (by decide)
  obtain ⟨b,mb,eb,kb⟩ := rows (row 10) (by decide)
  obtain ⟨c,mc,ec,kc⟩ := rows (row 18) (by decide)
  obtain ⟨d,md,ed,kd⟩ := rows (row 26) (by decide)
  have pair (g : Gate) (m : g ∈ exits2 F) (eq : key g.1 = K) :
      (g.1 ∈ (F.filter incoming).map val ++ base F ∧ key g.1 = K) ∧
      (g.2 ∈ (F.filter incoming).map val ++ base F ∧ key g.2 = K) := by
    obtain ⟨r,s,e,t,j⟩ := fromExit p m
    exact ⟨⟨locate r e,eq⟩,⟨locate s t,j.symm.trans eq⟩⟩
  have h : ∀ a' ∈ tickets a b c d,
      a'.2 ∈ (F.filter incoming).map val ++ base F ∧ key a'.2 = K := by
    intro q m
    simp only [tickets,List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (pair a ma ka).1
    · exact (pair a ma ka).2
    · exact (pair b mb kb).1
    · exact (pair b mb kb).2
    · exact (pair c mc kc).1
    · exact (pair c mc kc).2
    · exact (pair d md kd).1
    exact (pair d md kd).2
  have bal : balanced (tickets a b c d) := by
    intro x
    simp only [tickets,observe,(pair a ma ka).2.2,(pair b mb kb).2.2,
      (pair c mc kc).2.2,(pair d md kd).2.2,ka,kb,kc,kd]
    bv_decide
  have st : State (tickets a b c d) [0,1,2,4,8] := by
    refine ⟨.start,List.mem_cons_self,?_⟩
    change [1,1,2,2,4,4,8,8] ⊆ ([0,1,2,4,8] : List Nib)
    decide
  obtain ⟨L,T,U,u,v,w,f,j,_,st',l⟩ := traceAtKey (List.Subset.refl (F.filter incoming))
    (fun a m => (h a m).2) (circuitForest p.ok.1 (List.Subset.refl (base F)))
    (fun a m => (h a m).1) bal st
  have act (t : Nat) : TwoHoles.reads (atBit (L++T) t) = columnSig t := by
    apply actualReads
    all_goals rw [j _ (by unfold single;decide)]
    · rw [←ea];simp [tickets,subsum,val]
    · rw [←eb];simp [tickets,subsum,val]
    · rw [←ec];simp [tickets,subsum,val]
    · rw [←ed];simp [tickets,subsum,val]
  obtain ⟨S,q,y,k,h'⟩ := relocate coverage w
  have s : State S U := ⟨by rw [y];exact st'.reach,st'.zero,by rw [y];exact st'.live⟩
  have b' : balanced S := fun x => (k x).trans (f x)
  obtain ⟨D,V,sz,_,e,sub,reach,m⟩ := finishRoots q b' s
  obtain ⟨⟨r,x⟩,rfl⟩ := List.length_eq_one_iff.mp (sz.trans n)
  have eq (t : Nat) (mt : t ∈ axes8) : TwoHoles.reads (atBit L t) =
      if x.getLsbD t then columnSig t ^^^ r else columnSig t := by
    rw [←singleRead,sameReads e t,h' t mt]
    exact readEq _ _ _ (act t)
  have ok (t : Nat) (mt : t ∈ axes8) :
      (if x.getLsbD t then columnSig t ^^^ r else columnSig t) ∈ V := by
    rw [←eq t mt]
    exact sub (l (readsMem L u t mt))
  have kinds := (signatureCases reach (show r ∈ V from m List.mem_cons_self) ok).1
  have diff : columnSig i ≠ 0 ∧ columnSig i ≠ 5 ∧ columnSig i ≠ 10 ∧ columnSig i ≠ 15 := by
    exact (show ∀ t ∈ axes8, columnSig t ≠ 0 ∧ columnSig t ≠ 5 ∧ columnSig t ≠ 10 ∧
      columnSig t ≠ 15 by decide) i mi
  apply v i
  rw [eq i mi]
  split
  · bv_decide
  exact diff.1

theorem allBitsFromRows (p : Valid F)
    (rows : ∀ x ∈ primary (col 2), ∃ g ∈ exits2 F, val g = x ∧ key g.1 = K)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 1) (i : Nat) (mi : i ∈ axes8) : entryBit F K i := by
  have out : primary (col 2) ⊆ (exits2 F).map val := by
    intro x m
    obtain ⟨g,h,e,_⟩ := rows _ m
    exact List.mem_map.mpr ⟨g,h,e⟩
  exact allBitsFromRowsOf p rows (fun _ => exactReadsMem p out num z) n i mi

theorem allBitsHere (p : Valid F) (out : primary (col 2) ⊆ (exits2 F).map val)
    (num : (F.filter incoming).length = 15) (z : (F.filter aux2).length = 0)
    (n : effective F = 1) (same : ∀ g ∈ exits2 F, key g.1 = K)
    (i : Nat) (mi : i ∈ axes8) : entryBit F K i := by
  apply allBitsFromRows p _ num z n i mi
  intro x m
  obtain ⟨g,h,e⟩ := List.mem_map.mp (out m)
  exact ⟨g,h,e,same g h⟩
end MC.Cut.Strip.Fold.Triad.Exterior
