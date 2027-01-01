import Quartets
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 4000000
noncomputable section
open Classical

variable {t : Bool} {gs : List Gate} {l h j d e : Mask} {H : Word} {p : Mask × Mask}

def Pick (t : Bool) (gs : List Gate) (l : Mask) (p : Mask × Mask) (w : Word) :=
  Connects t gs l p w ∧ w ∈ (((table (core t))[p.1]?).getD []).map (insertBit (p.1 ^^^ l))

def selectV (t : Bool) (gs : List Gate) (l : Mask) (p : Mask × Mask) :=
  if a : ∃ w, Pick t gs l p w then Classical.choose a else []

theorem picked (i : h ∈ neighbors t gs l) (m : d ∈ repLinks t gs h) :
    Pick t gs l (h,d) (selectV t gs l (h,d)) := by
  obtain ⟨mh,_,b,mb,g,mg,pg⟩ := neighborOK i
  obtain ⟨md,r⟩ := linkMem.mp m
  obtain ⟨v,mv,s⟩ := witness3 (helperOk mh).1 (listedRep md) r
  have eq : h ^^^ l = b := by have := eqn_xor pg; bv_decide
  have a : ∃ w, Pick t gs l (h,d) w :=
    ⟨_,⟨b,mb,g,mg,pg,v,s,rfl⟩,List.mem_map.mpr ⟨v,mv,by simp [eq]⟩⟩
  rw [selectV,dif_pos a]
  exact Classical.choose_spec a

def cluster (t : Bool) (gs : List Gate) (l h : Mask) :=
  (repLinks t gs h).map fun d => selectV t gs l (h,d)

theorem pack (t : Bool) (gs : List Gate) (l : Mask) (H : Word) :
    H.flatMap (cluster t gs l) = (claims t gs H).map (selectV t gs l) := by
  simp [claims,List.map_flatMap,Function.comp_def]
  rfl

theorem partsOfClaim (s : H ⊆ neighbors t gs l) (i : p ∈ claims t gs H) :
    p.1 ∈ neighbors t gs l ∧ p.2 ∈ repLinks t gs p.1 := by
  obtain ⟨h,x,y⟩ := List.mem_flatMap.mp i
  obtain ⟨d,z,rfl⟩ := List.mem_map.mp y
  exact ⟨s x,z⟩

theorem readPick (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (s : H ⊆ neighbors t gs l) (i : p ∈ claims t gs H) :
    ∃ f, ∀ q ∈ claims t gs H, parity f (selectV t gs l q) = (f l ^^ (p == q)) := by
  obtain ⟨a,b⟩ := partsOfClaim s i
  obtain ⟨f,tag⟩ := perturb wf fr (Sharing.flag p.1 p.2)
  refine ⟨f,fun q u => ?_⟩
  obtain ⟨c,d⟩ := partsOfClaim s u
  have r := evaluateContact m (linkMem.mp b).1 (neighborOK a).1 (neighborOK c).1 (picked c d).1 tag
  exact r

theorem injMapND {α β : Type} {L : List α} {f : α → β} (nd : L.Nodup)
    (inj : ∀ a ∈ L, ∀ b ∈ L, f a = f b → a = b) : (L.map f).Nodup := by
  induction L with
  | nil => simp
  | cons x L ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_,ih b fun y i z j => inj _ (List.mem_cons_of_mem _ i) _ (List.mem_cons_of_mem _ j)⟩
    intro m
    obtain ⟨y,i,e⟩ := List.mem_map.mp m
    exact a (inj _ (List.mem_cons_of_mem _ i) _ List.mem_cons_self e ▸ i)

theorem chosenND (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (nd : H.Nodup) (s : H ⊆ neighbors t gs l) : (H.flatMap (cluster t gs l)).Nodup := by
  rw [pack]
  apply injMapND (claimsND wf fr t nd)
  intro p i q j e
  obtain ⟨f,r⟩ := readPick wf fr m s i
  have a := r p i
  rw [e,r q j,beq_self_eq_true] at a
  apply Classical.byContradiction;intro h
  rw [show (p == q) = false from beq_eq_false_iff_ne.mpr h] at a
  cases z : f l <;> simp [z] at a

theorem paritySame (f : Mask → Bool) (L : Bundle) (b : Bool) (p : ∀ w ∈ L, parity f w = b) :
    parity f L.flatten = (decide (L.length % 2 = 1) && b) := by
  induction L with
  | nil => rfl
  | cons x L ih =>
    rw [List.flatten_cons,parity_append,p _ List.mem_cons_self,
      ih (fun w u => p w (List.mem_cons_of_mem _ u)),List.length_cons]
    by_cases e : L.length % 2 = 1
    · simp [e,show (L.length+1)%2 ≠ 1 by omega]
    simp [e,show (L.length+1)%2 = 1 by omega]

theorem chosenSix (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (nd : H.Nodup) (s : H ⊆ neighbors t gs l) (k : (H.flatMap (cluster t gs l)).length = 6) :
    reduceWord (H.flatMap (cluster t gs l)).flatten ≠ [] := by
  have n := claimsND wf fr t nd
  have p := fun x i => readPick wf fr m s (p:=x) i
  rw [pack,List.length_map] at k
  rw [pack]
  generalize claims t gs H = L at p n k ⊢
  cases L with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨f,r⟩ := p x List.mem_cons_self
    have a := r x List.mem_cons_self
    have b : ∀ w ∈ xs.map (selectV t gs l), parity f w = f l := by
      intro w mw
      obtain ⟨y,i,rfl⟩ := List.mem_map.mp mw
      have ne : x ≠ y := by rintro rfl;exact (List.nodup_cons.mp n).1 i
      rw [r y (List.mem_cons_of_mem x i),show (x == y) = false from beq_eq_false_iff_ne.mpr ne,Bool.xor_false]
    intro z
    have e := congrArg (parity f) z
    rw [reduceEval,List.map_cons,List.flatten_cons,parity_append,a,paritySame _ _ _ b] at e
    rw [List.length_cons] at k
    simp only [List.length_map,show xs.length = 5 by omega,beq_self_eq_true] at e
    change ((f l ^^ true) ^^ (true && f l)) = false at e
    cases z : f l <;> simp [z] at e

theorem clusterSize (t : Bool) (gs : List Gate) (l h : Mask) :
    (cluster t gs l h).length = rCount t gs h := List.length_map _

theorem clusterChoice (wf : wellFormed gs) (fr : Fresh gs) (m : l ∈ absent t gs)
    (i : h ∈ neighbors t gs l) :
    cluster t gs l h ∈ choices (((menus t)[l]?).getD []) (rCount t gs h) := by
  obtain ⟨mh,k,b,mb,g,_,pg⟩ := neighborOK i
  have eq : h ^^^ b = l := by have := eqn_xor pg;bv_decide
  have nd : (cluster t gs l h).Nodup := by
    simpa using chosenND wf fr m (H:=[h]) (by simp) (by simpa using i)
  let V := ((table (core t))[h]?).getD []
  have sub : cluster t gs l h ⊆ V.map (insertBit b) := by
    intro w j
    obtain ⟨d,u,rfl⟩ := List.mem_map.mp j
    have a := (picked i u).2
    change _ ∈ V.map (insertBit (h ^^^ l)) at a
    rw [show h ^^^ l = b by bv_decide] at a
    exact a
  have r := subLen nd sub
  rw [clusterSize,List.length_map] at r
  have c : (h,V) ∈ candidates t := by
    refine List.mem_filter.mpr ⟨Std.HashMap.mem_toList_iff_getElem?_eq_some.mpr ?_,decide_eq_true (Nat.le_trans k r)⟩
    unfold V at r ⊢
    cases e : (table (core t))[h]? with
    | none => simp [e] at r;omega
    | some v => rfl
  have a := menuEntry c mb
  rw [eq] at a
  rw [← clusterSize t gs l h]
  apply choice_mem a sub nd
  rw [clusterSize]
  have : rCount t gs h ≤ 3 := (repLimit wf fr mh).1
  omega
end
end MC.Reverse
