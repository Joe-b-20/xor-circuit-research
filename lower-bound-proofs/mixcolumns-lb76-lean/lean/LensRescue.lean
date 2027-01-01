import LensShift
namespace MC.Cut.Strip.Lens
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G T : List Gate} {i j k : Nat} {x y : Mask} {g : Gate} {I J : Word}

variable {t : Nat} {h : Gate}

theorem basicAux (F : List Gate) (a : ¬dropHigh i) : Aux F t h i := by
  have y := (boxInfo (stage F) i F).2.1
  rw [if_neg a] at y
  intro x m _ n;exact (n (y ▸ m)).elim

theorem enough (p : Valid F) (q : LocalPivot F t h (block i)) (s : i ∈ positions) : Aux F t h i := by
  by_cases a : dropHigh i
  · have z : i = 1 ∨ i = 4 := by simpa [dropHigh] using a
    have m1 : i-1 ∈ positions := by rcases z with rfl|rfl <;> decide
    have m2 : ¬dropHigh (i-1) := by rcases z with rfl|rfl <;> decide
    intro x m u n
    obtain ⟨d,e⟩ := agree p q a s m u n
    obtain ⟨g,f,v,_⟩ := ((boxInfo (stage F) i F).2.2 x m).resolve_left n
    have r : x ∈ wires F := v ▸ tailVal (List.mem_map_of_mem f)
    have u1 : usedAt F (i-1) x := by
      rcases z with rfl|rfl
      · exact borrowed (i:=0) (.inl rfl) m u
      exact borrowed (i:=3) (.inr rfl) m u
    have k := (runChange p (i:=i-1) (by rw [blockEq a];exact q) m1 (basicAux F m2) (List.Subset.refl _) p.ok.1).2 _ r u1 n
    rw [Bundle.plain _ m2,←d] at k
    by_cases v : changeAt t h i x = 0
    · rw [v];exact List.mem_cons_self
    apply List.mem_cons_of_mem
    apply List.mem_append.mpr;right
    rw [Bundle.carry,if_pos a]
    exact List.mem_filter.mpr ⟨List.mem_append.mpr ((List.mem_append.mp k).imp_right
      (fun b => (List.mem_cons.mp b).resolve_left v)),beq_iff_eq.mpr e⟩
  exact basicAux _ a

def Works (P : Bundle.Plan) (i : Nat) :=
  containsAll (Bundle.supply P i) (P.run i) ∧ primary (col i) ⊆ Bundle.stock P i

theorem doOne (p : Valid F) (q : LocalPivot F t h (block j)) (a : j ∈ positions) :
    Works (rerun F t h) j := by
  have r := runChange p q a (enough p q a) (List.Subset.refl _) p.ok.1
  refine ⟨r.1,?_⟩
  intro x m
  by_cases n : x ∈ stage F
  · exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_append.mpr (.inl n))))
  have k := r.2 x (p.ok.2 _ ((Zones.zoneSeeds _ a).2.2 m)) (selected m) n
  rw [changeOut a m] at k
  exact k

theorem validRerun (p : Valid F) (q : Pivot F t h) : Bundle.Valid (rerun F t h) :=
  ⟨p.ok.1,p.fr,fun j a => (doOne p (q.restrict j) a).1,
    fun j a => (doOne p (q.restrict j) a).2⟩

def slots (F : List Gate) := positions.flatMap fun i =>
  (F.filter (privateAt F i)).map fun g => (i,g)

theorem slot (m : g ∈ F) (u : i ∈ usesAt F g) : (i,g) ∈ slots F := by
  obtain ⟨s,h⟩ := List.mem_filter.mp u
  exact List.mem_flatMap.mpr ⟨i,s,List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨m,h⟩,rfl⟩⟩

theorem count (F : List Gate) (P : Nat → Gate → Bool) :
    ((slots F).filter fun w => P w.1 w.2).length =
    (positions.map fun i => (F.filter fun g => privateAt F i g && P i g).length).sum := by
  unfold slots;generalize positions = L
  induction L with
  | nil => simp
  | cons i L ih =>
    rw [List.flatMap_cons,List.filter_append,List.length_append,ih,List.map_cons,List.sum_cons]
    congr 1
    rw [List.filter_map,List.length_map,List.filter_filter]
    congr 1;apply List.filter_congr;intro g m;exact Bool.and_comm _ _

def saving (F : List Gate) (P : Nat → Gate → Bool) :=
  ((slots F).filter fun w => !(P w.1 w.2)).length

theorem raw (F : List Gate) : routedCost F = kept F + (slots F).length := by
  have y := count F (fun _ _ => true)
  have u : (slots F).filter (fun _ => true) = slots F := List.filter_eq_self.mpr (fun _ _ => rfl)
  simp only [u,Bool.and_true] at y
  rw [y];rfl

theorem bill (F : List Gate) (P : Nat → Gate → Bool) :
    routedCost F = kept F + (positions.map fun i =>
       (F.filter fun g => privateAt F i g && P i g).length).sum + saving F P := by
  rw [raw,←count,saving,Nat.add_assoc]
  congr 1
  generalize slots F = L
  induction L with
  | nil => simp
  | cons a L ih =>
    rw [List.length_cons,List.filter_cons,List.filter_cons]
    cases P a.1 a.2 <;> simp <;> omega

theorem price (p : Valid F) : 88 + saving F (live F) ≤ routedCost F := by
  have v : cost F + saving F (live F) = routedCost F := (bill F (live F)).symm
  have := projected88 p;omega

theorem shiftedPrice (p : Valid F) (q : Pivot F t h) :
    88 + saving F (neededAt t h) ≤ routedCost F := by
  have b := Bundle.cost88 (validRerun p q)
  have eq : Bundle.size (rerun F t h) = fun i =>
      (F.filter fun g => privateAt F i g && neededAt t h i g).length := by
    funext i;simp [Bundle.size,rerun,replay]
  rw [Bundle.totalCost,eq] at b
  rw [bill F (neededAt t h)]
  exact Nat.add_le_add_right b _

theorem double {P : Nat → Gate → Bool} (m : g ∈ F) (u : i ∈ usesAt F g) (a : ¬ P i g)
    (n : h ∈ F) (v : j ∈ usesAt F h) (b : ¬ P j h) (d : (i,g) ≠ (j,h)) :
    2 ≤ saving F P := by
  let M := (slots F).filter fun w => !(P w.1 w.2)
  have w : [(i,g),(j,h)] ⊆ M := by
    intro x l
    simp only [List.mem_cons,List.not_mem_nil,or_false] at l
    rcases l with rfl|rfl
    · exact List.mem_filter.mpr ⟨slot m u,by simpa using a⟩
    exact List.mem_filter.mpr ⟨slot n v,by simpa using b⟩
  exact subLen (show [(i,g),(j,h)].Nodup from List.nodup_cons.mpr ⟨fun e => d (List.mem_singleton.mp e),by simp⟩) (ys:=M) (fun _ x => w x)

end
end MC.Cut.Strip.Lens
