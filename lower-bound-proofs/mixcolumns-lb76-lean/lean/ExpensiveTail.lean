import StraightGate
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}
variable {I : Word} {L : List Nat}

/-- Every possible way of constructing both requests jointly, beginning at
    this particular projected stage, takes at least five added gates. -/
def Expensive (P : Bundle.Plan) (I : Word) :=
  ∀ Q, Build [] Q → top P ⊆ top Q → I ⊆ top Q →
    Bundle.totalCost P + 5 ≤ Bundle.totalCost Q

theorem missingRequest (b : Build [] P) (num : I.length ≤ 2)
    (l : ∀ x ∈ I, localTo 1 x ∨ localTo 2 x) (e : Expensive P I) :
    ∃ i, (i = 1 ∨ i = 2) ∧ stripe i ∈ I ∧ ¬Useful (top P) i := by
  apply Classical.byContradiction;intro h
  obtain ⟨Q,d,v,y,z⟩ := ReaderCount.buyList b l (fun i a w =>
    Classical.byContradiction fun n => h ⟨i,a,w,n⟩)
  have := e Q d v y;omega

theorem singleRequest (b : Build [] P) (s : t ∈ positions)
    (h : stripe t ∈ I) (l : ∀ x ∈ I, localTo 1 x ∨ localTo 2 x)
    (n : I.length ≤ 2) (e : Expensive P I) :
    ∃ y ∈ I, (I = [stripe t,y] ∨ I = [y,stripe t]) ∧
      ¬localTo t y ∧ ∀ a ∈ top P, ∀ d ∈ top P, a ^^^ d ≠ y := by
  have full : localTo t (stripe t) := by simp [localTo]
  obtain ⟨Q,u,j,d,_,k⟩ := keepPair (x:=stripe t) (y:=stripe t) b s full full
  have w : ∃ y ∈ I, I = [stripe t,y] ∨ I = [y,stripe t] := by
    match I with
    | [] => simp at h
    | [i] =>
      have q : [i] ⊆ top Q := by
        have a : stripe t = i := by simpa using h
        rw [←a];simp [d]
      have := e Q u j q;omega
    | [i,y] =>
      simp at h;rcases h with rfl|rfl
      · exact ⟨y,by simp,.inl rfl⟩
      exact ⟨i,by simp,.inr rfl⟩
    | _::_::_::_ => simp at n
  obtain ⟨y,m,c⟩ := w
  refine ⟨y,m,c,?_,?_⟩
  · intro z
    obtain ⟨R,o,q,f,g,h⟩ := keepPair (x:=stripe t) (y:=y) b s full z
    have := e R o q (by rcases c with rfl|rfl <;> simp [f,g])
    omega
  intro a ha r hr eq
  have y1 := l _ m
  have lane : singleLane (a ^^^ r) := by
    rw [eq]
    rcases y1 with f|f
    · exact laneOf (by decide : 1 ∈ positions) f
    exact laneOf (by decide : 2 ∈ positions) f
  obtain ⟨R,o,w,v,cost⟩ := u.extendBase (j ha) (j hr) lane
  rw [eq] at v
  have keep := w.base d
  have := e R o (j.trans w.base) (by rcases c with rfl|rfl <;> simp [keep,v])
  omega

theorem missingOriginal {t : Nat} {n : Nat} (q : Batch F L ρ n) (im : Images F P ρ)
    (s : t = 1 ∨ t = 2) (h : stripe t ∈ I.map ρ) (z : ¬Useful (top P) t) :
    t ∉ L ∧ ¬Useful (stage F) t ∧ ∃ x ∈ I, x &&& stripe t = stripe t := by
  have a : t ∈ positions := by rcases s with rfl|rfl <;> decide
  have b : t + 1 ∈ positions := by rcases s with rfl|rfl <;> decide
  obtain ⟨x,m,e⟩ := List.mem_map.mp h
  have see (x : Mask) : seeAt t (seeAt (t+1) x) = x &&& stripe t := by
    have a : Lens.window t &&& Lens.window (t+1) = stripe t := by
      rcases s with rfl|rfl <;> decide
    unfold seeAt;bv_decide
  have eq : ρ (x &&& stripe t) = stripe t := by
    rw [←see,←q.lin.comm _ a,←q.lin.comm _ b,see,e];bv_decide
  have d : t ∉ L := fun w => q.noFullOn _ a w _ (by unfold localTo;bv_decide) eq
  rw [q.outside _ a d _ (by unfold localTo;bv_decide)] at eq
  refine ⟨d,?_,_,m,eq⟩
  rintro ⟨y,m,v,n⟩
  have k := im _ m
  rw [q.outside _ a d _ v] at k
  exact z ⟨y,k,v,n⟩

theorem projectedPrice (q : Frame F 2 0 3 7 u v X Y Z)
    (l : F.length ≤ 77) (a : Batch F [u,v] ρ 10)
    (hy : ρ Y = 0) (hz : ρ Z = 0)
    (b : Build [] P) (im : Images F P ρ) (fix : Repair P ρ 10)
    (c : Bundle.totalCost P ≤ kept F) :
    F.length = 77 ∧ (F.filter (freeMap F ρ)).length = 4 ∧ Bundle.totalCost P = kept F ∧
    Expensive P ((targets F 2 7).map ρ) ∧
    ∃ i, (i = 1 ∨ i = 2) ∧ i ∉ [u,v] ∧ ¬Useful (stage F) i ∧
      (∃ x ∈ targets F 2 7, x &&& stripe i = stripe i) ∧
      ∃ y ∈ (targets F 2 7).map ρ,
        ((targets F 2 7).map ρ = [stripe i,y] ∨ (targets F 2 7).map ρ = [y,stripe i]) ∧
        ¬localTo i y ∧ ∀ a ∈ top P, ∀ d ∈ top P, a ^^^ d ≠ y := by
  have p := q.ok
  have hu : u ≠ 7 := by
    intro eq;subst u
    obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F 0).length by rw [q.byy.count];decide)
    have := (only7 (ReaderCount.bandDistrict p q.byy) (List.mem_filter.mp (arrival.mp m).2.1).1
      (arrival.mp m).2.2.1).2
    omega
  have hv : v ≠ 7 := by
    intro eq;subst v
    obtain ⟨g,m⟩ := List.exists_mem_of_length_pos (show 0 < (arrivals F 3).length by rw [q.bz.count];decide)
    have := (only7 (ReaderCount.bandDistrict p q.bz) (List.mem_filter.mp (arrival.mp m).2.1).1
      (arrival.mp m).2.2.1).2
    omega
  have eq := a.outside 7 q.bx.pos (by simp [Ne.symm hu,Ne.symm hv])
  obtain ⟨w,_,_⟩ := ReaderCount.solo p q.bx q.nx a.lin eq q.away hy hz
  have yz : Y ≠ Z := fun e => q.ind.2.2.2.2 (.inr (.inr (.inl e.symm)))
  have save := fourEither p q.ind.2.1 q.ind.2.2.1 yz (bandReaders p q.byy)
    (bandReaders p q.bz) a.lin hy hz
  have n := w.q.count q.nx;rw [q.bx.count] at n
  have loc : ∀ x ∈ (targets F 2 7).map ρ, localTo 1 x ∨ localTo 2 x := fun _ m => (w.region m).1 rfl
  have bound (Q : Bundle.Plan) (d : Build [] Q) (inc : top P ⊆ top Q)
      (z : (targets F 2 7).map ρ ⊆ top Q) :
      88 + (F.filter (freeMap F ρ)).length + kept F ≤ F.length + 10 + Bundle.totalCost Q := by
    obtain ⟨A,t,f,_,_,m,cost⟩ := relayRun p a.lin.linear w.same (w.border z)
      d (fun _ h => inc (im _ h)) p.ok.1 (List.Subset.refl _)
    change Bundle.totalCost A + (F.filter (freeMap F ρ)).length + kept F ≤
      Bundle.totalCost Q + F.length at cost
    have pay : Paid A ρ := by
      intro i s x k
      have x1 := (a.lin.comm i s x).trans (congrArg ρ (Lens.dest s k))
      rw [← x1]
      exact (m _ (p.ok.2 _ (RankEdit.over i s k))).get i ⟨s,selected k,fun _ => x1⟩
    obtain ⟨R,o,r⟩ := fix A t (inc.trans f) pay
    have := Bundle.cost88 o;omega
  obtain ⟨Q,g,t,j,h⟩ := ReaderCount.price q.rich a b im n loc
  have cap := bound Q g t j
  have expensive : Expensive P ((targets F 2 7).map ρ) := by
    intro W o e s;have := bound W o e s;omega
  have num : ((targets F 2 7).map ρ).length ≤ 2 := by simpa using n
  obtain ⟨i,s,x,y⟩ := missingRequest b num loc expensive
  obtain ⟨z,neg,o⟩ := missingOriginal a im s x y
  have m : i ∈ positions := by rcases s with rfl|rfl <;> decide
  exact ⟨by omega,by omega,by omega,expensive,i,s,z,neg,o,singleRequest b m x loc num expensive⟩

#print axioms projectedPrice
end
end MC.Cut.Strip.Fold.Triad.Drop
