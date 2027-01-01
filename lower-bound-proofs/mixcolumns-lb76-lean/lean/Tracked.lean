import Moments
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 3000000
set_option maxRecDepth 6500

def respected (M : Mask → Mask) (K : Word) (g : Gate) :=
  ((eqn g).all K.contains) && (xx ((eqn g).map M) == 0)
def neededStep (M : Mask → Mask) (K : Word) (g : Gate) :=
  K.contains (val g) && !respected M K g
def seeds (M : Mask → Mask) (K : Word) (L : List Gate) :=
  (L.filter (neededStep M K)).map fun g => M (val g)

variable {t : Bool} {K : Word} {gs : List Gate}

theorem trackedGrowth (M : Mask → Mask) (hz : ∀ x ∈ inputs, M x = 0) (K : Word) (wf : wellFormed gs) :
    ∀ x ∈ wires gs, x ∈ K → M x ∈ sums (seeds M K gs) := by
  induction gs with
  | nil =>
    intro x m _
    rw [hz x m]
    exact zero _
  | cons g gs ih =>
    obtain ⟨⟨a,b⟩,w⟩ := wf_cons.mp wf
    have prev : sums (seeds M K gs) ⊆ sums (seeds M K (g::gs)) := by
      intro v hv
      by_cases p : neededStep M K g = true
      · simpa only [seeds,List.filter_cons,p,if_true,List.map_cons,sums] using
          (show v ∈ sums (seeds M K gs) ++ (sums (seeds M K gs)).map (M (val g) ^^^ ·)
            from List.mem_append.mpr (.inl hv))
      simpa [seeds,List.filter_cons,p] using hv
    intro x m u
    rcases List.mem_cons.mp m with rfl|o
    · by_cases p : neededStep M K g = true
      · simp only [seeds,List.filter_cons,p,if_true,List.map_cons,sums]
        exact List.mem_append.mpr (.inr (List.mem_map.mpr ⟨_,zero _,BitVec.xor_zero⟩))
      have k : respected M K g = true := by simpa [neededStep,u] using p
      simp [respected,eqn,xx] at k
      obtain ⟨⟨l,r,_⟩,z⟩ := k
      have e : M (val g) = M g.1 ^^^ M g.2 := by bv_decide
      rw [e]
      exact prev (add (ih w _ a l) (ih w _ b r))
    exact prev (ih w _ o u)

theorem trackedWidth (M : Mask → Mask) (agree : ∀ x ∈ core t, M x = lab t x) (ok : Run t gs) (c : core t ⊆ K) :
    width t ≤ (gs.filter (neededStep M K)).length := by
  obtain ⟨_,sp,w,nd,_⟩ := facts t
  have h : sums ((special t).map (lab t)) ⊆ sums (seeds M K gs) := by
    apply included
    intro v hv
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hv
    rw [← agree u (sp u hu).1]
    exact trackedGrowth M (fun x i => (agree x (List.mem_append.mpr (.inl i))).trans ((facts t).1 x i)) _ ok.1 u (ok.2 (sp u hu).1) (c (sp u hu).1)
  have le := Sharing.length_le nd (fun _ m => h m)
  rw [sumsize,sumsize,w,seeds,List.length_map] at le
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp le

theorem room (M : Mask → Mask) (agree : ∀ x ∈ core t, M x = lab t x) (ok : Run t gs) (fr : Fresh gs) (c : core t ⊆ K) :
    32 + width t + (gs.filter (respected M K)).length ≤ K.length := by
  have n : (wires gs).Nodup := by
    clear ok
    induction gs with
    | nil => exact (List.nodup_append.mp (endpoints t).2.2.2.2.2.2.1).1
    | cons g gs ih => exact List.nodup_cons.mpr ⟨fr.1,ih fr.2⟩
  have s : ((wires gs).filter K.contains).length ≤ K.length :=
    subLen (n.filter _) fun _ m => List.contains_iff_mem.mp (List.mem_filter.mp m).2
  have p : (inputs.filter K.contains) = inputs := List.filter_eq_self.mpr fun x i =>
    List.contains_iff_mem.mpr (c (List.mem_append.mpr (.inl i)))
  have a (L : List Gate) : (L.filter (neededStep M K)).length +
      (L.filter (respected M K)).length = ((L.map val).filter K.contains).length := by
    induction L with
    | nil => rfl
    | cons g L ih =>
      have r : respected M K g = true → K.contains (val g) = true := fun i =>
        List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp i).1 _ (by simp [eqn])
      have z : neededStep M K g = (K.contains (val g) && !respected M K g) := rfl
      simp only [List.filter_cons,List.map_cons,z]
      cases l : K.contains (val g) <;> cases k : respected M K g <;>
        simp only [Bool.not_false,Bool.not_true,Bool.true_and,Bool.false_and,
          Bool.false_eq_true,if_true,if_false,List.length_cons] <;> try omega
      have := r k;rw [l] at this;contradiction
  rw [wires,List.filter_append,List.length_append,p,← a] at s
  have := trackedWidth M agree ok c
  have : inputs.length = 32 := rfl
  omega

noncomputable section
def anchors (t : Bool) (gs : List Gate) :=
  (helpers t gs).filter fun h => decide (0 < rCount t gs h)
def tracked (t : Bool) (gs : List Gate) := core t ++ listed t gs ++ anchors t gs
def claim (t : Bool) (gs : List Gate) (g : Gate) : Mask × Mask :=
  (xx ((eqn g).filter (anchors t gs).contains), xx ((eqn g).filter (listed t gs).contains))
def book (t : Bool) (gs : List Gate) :=
  (gs.filter (respected (lab t) (tracked t gs))).map (claim t gs)

theorem listedEven {e : Mask} (m : e ∈ listed t gs) : oddMask e = false := by
  obtain ⟨u,hu,v,hv,eq,_⟩ := listedRep m
  rw [eq,odd_additive _ _,boundary_odd t _ hu,boundary_odd t _ hv];rfl

theorem contactEntry {h b e : Mask} {g : Gate} (m : g ∈ gs) (p : (eqn g).Perm [h,b,e])
    (hb : h ∈ core t ∨ h ∈ anchors t gs) (mb : b ∈ core t) (me : e ∈ listed t gs) :
    ((if h ∈ anchors t gs then h else 0),e) ∈ book t gs := by
  have k : h = b ^^^ e := eqn_xor p
  have oh : oddMask h = true := by rw [k,odd_additive _ _,boundary_odd _ _ mb,listedEven me];rfl
  have nl (x : Mask) (o : oddMask x = true) : x ∉ listed t gs :=
    fun r => by simp [listedEven r] at o
  have na : b ∉ anchors t gs := fun i => (helperOk (List.mem_filter.mp i).1).1 mb
  have ne : e ∉ anchors t gs := by
    intro i
    have := (helperOk (List.mem_filter.mp i).1).2
    simp [listedEven me] at this
  have labRule : lab t h = lab t b ^^^ lab t e := by
    obtain ⟨x,hx,y,hy,z,_⟩ := listedRep me
    rw [k]
    exact ((facts t).2.2.2.2 b mb).2 _ (z.symm ▸ in_pairs hx hy)
  refine List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,?_⟩,?_⟩
  · apply (Bool.and_eq_true _ _).mpr
    constructor
    · apply List.all_eq_true.mpr
      intro w mw
      apply List.contains_iff_mem.mpr
      rcases List.mem_cons.mp (p.mem_iff.mp mw) with rfl | i
      · simp [tracked];exact hb.imp_right Or.inr
      rcases List.mem_cons.mp i with rfl|i
      · simp [tracked,mb]
      rw [List.mem_singleton.mp i];simp [tracked,me]
    apply beq_iff_eq.mpr
    rw [xx_perm (p.map (lab t))]
    simp [xx,labRule]
  · unfold claim
    rw [xx_perm (p.filter _),xx_perm (p.filter _)]
    by_cases hh : h ∈ anchors t gs <;>
      simp [xx,hh,na,ne,me,nl h oh,nl b (boundary_odd t _ mb)]

def claims (t : Bool) (gs : List Gate) (H : Word) :=
  H.flatMap fun h => (repLinks t gs h).map fun e => (h,e)

theorem claimsND (wf : wellFormed gs) (fr : Fresh gs) (t : Bool)
    {H : Word} (n : H.Nodup) : (claims t gs H).Nodup := by
  induction H with
  | nil => simp [claims]
  | cons h H ih =>
    obtain ⟨p,q⟩ := List.nodup_cons.mp n
    simp only [claims,List.flatMap_cons]
    refine List.nodup_append.mpr ⟨?_,ih q,?_⟩
    · have k : (repLinks t gs h).Nodup := (listedND wf fr t).filter _
      exact k.map _ (fun x y ne r => ne (Prod.mk.inj r).2)
    intro a m b j e
    subst b
    obtain ⟨l,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨u,i,d⟩ := List.mem_flatMap.mp j
    obtain ⟨_,_,eq⟩ := List.mem_map.mp d
    exact p ((Prod.mk.inj eq).1 ▸ i)

theorem countedClaims (wf : wellFormed gs) (fr : Fresh gs) (t : Bool) :
    (listed t gs).length + (claims t gs (helpers t gs)).length ≤
      (gs.filter (respected (lab t) (tracked t gs))).length := by
  let L := (listed t gs).map fun x => ((0:Mask), x)
  let H := helpers t gs
  have d : L.Nodup := (listedND wf fr t).map _ (fun x y ne r => ne (Prod.mk.inj r).2)
  have b : (L ++ claims t gs H).Nodup := by
    refine List.nodup_append.mpr ⟨d,claimsND wf fr t ((ndOdd fr).filter _),?_⟩
    intro x m y n e
    subst y
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp m
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp n
    obtain ⟨_,_,eq⟩ := List.mem_map.mp i
    have oh := (helperOk (t:=t) (gs:=gs) mh).2
    rw [(Prod.mk.inj eq).1] at oh
    contradiction
  have s : L ++ claims t gs H ⊆ book t gs := by
    intro x m
    rcases List.mem_append.mp m with i|i
    · obtain ⟨u,mu,rfl⟩ := List.mem_map.mp i
      obtain ⟨a,ha,b,hb,_,g,mg,p⟩ := listedRep mu
      have na : a ∉ anchors t gs := fun j => (helperOk (List.mem_filter.mp j).1).1 ha
      simpa [na] using contactEntry mg p (.inl ha) hb mu
    obtain ⟨h,mh,i⟩ := List.mem_flatMap.mp i
    obtain ⟨e,me,rfl⟩ := List.mem_map.mp i
    have ha : h ∈ anchors t gs := List.mem_filter.mpr ⟨mh,decide_eq_true (List.length_pos_of_mem me)⟩
    obtain ⟨l,b,hb,g,mg,p⟩ := linkMem.mp me
    simpa [ha] using contactEntry mg p (.inr ha) hb l
  simpa only [L,H,book,List.length_append,List.length_map] using subLen b s

theorem repeatCost (t : Bool) (gs : List Gate) :
    repeatRank t gs + (anchors t gs).length = ((claims t gs (helpers t gs)).length : Int) := by
  unfold repeatRank stat anchors
  generalize helpers t gs = H
  induction H with
  | nil => simp [claims,total]
  | cons h H ih =>
    simp only [claims,List.flatMap_cons,List.length_append,List.length_map,
      total_cons,List.filter_cons,decide_eq_true_eq,extraR,rCount] at ih ⊢
    split <;> simp only [List.length_cons,Int.natCast_add,Int.natCast_one] <;> omega

theorem repeatBound (ok : Run t gs) (fr : Fresh gs) :
    repeatRank t gs ≤ (if t then 28 else 20 : Int) := by
  have a := room (lab t) (fun _ _ => rfl) ok fr (K:=tracked t gs) fun _ m =>
    List.mem_append.mpr (.inl (List.mem_append.mpr (.inl m)))
  have b := countedClaims ok.1 fr t
  have c := repeatCost t gs
  have size : (core t).length = 64 := by cases t <;> rfl
  rw [tracked,List.length_append,List.length_append,size] at a
  unfold tracked at b
  cases t <;> simp only [width,if_true,Bool.false_eq_true,if_false] at * <;> omega

#print axioms MC.Reverse.repeatBound
end
end MC.Reverse
