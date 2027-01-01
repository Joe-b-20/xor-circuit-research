import DropBoundary
namespace MC.Cut.Strip.Fold.Triad.Drop
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {P Q : Bundle.Plan} {ρ : Mask → Mask} {f : Nib}
variable {A : Nat → Mask → Prop} {V : Nat → Mask → Mask} {D : Gate → Bool}

/-- The spans below use actual 32-bit masks from the proposed circuit. -/
def Spanned (M : List (Nat × Mask)) (x : Mask) :=
  ∀ D : Mask → Prop, Portals.Space D → (∀ w ∈ M, D w.2) → D x

def reduces (M : List (Nat × Mask)) (x : Mask) :=
  ∃ i ∈ positions, ∃ y, localTo i y ∧ Spanned M (x ^^^ y)

def clearCone (F : List Gate) (M : List (Nat × Mask)) (x : Mask) :=
  ∀ y, Leads F y x → reduces M y

def cut (M : List (Nat × Mask)) (x : Mask) (i : Nat) :=
  Spanned M (x &&& stripe i)

def copies (F : List Gate) (M : List (Nat × Mask)) (x : Mask) :=
  positions.filter fun i => decide (usedAt F i x ∧ ¬(dropHigh i ∧ usedAt F (i-1) x ∧ cut M x i))

def known (F : List Gate) (M : List (Nat × Mask)) (x : Mask) :=
  Spanned M x ∨ ∃ y ∈ stage F, Spanned M (x ^^^ y)

def removedBy (F : List Gate) (M : List (Nat × Mask)) (g : Gate) :=
  decide (val g ∉ stage F ∧ (known F M (val g) ∨ Spanned M g.1 ∨ Spanned M g.2))

def extraBy (F : List Gate) (M : List (Nat × Mask)) (g : Gate) :=
  if val g ∈ stage F ∨ removedBy F M g ∨ clearCone F M (val g) then 0
  else (copies F M (val g)).length - 1

def extraTotal (F : List Gate) (M : List (Nat × Mask)) :=
  (F.map (extraBy F M)).sum

variable {M : List (Nat × Mask)}

theorem slice (l : Lin ρ) (s : i ∈ positions) (x : Mask) :
    ρ (x &&& stripe i) = ρ x &&& stripe i := by
  let D := fun w : Mask => ∀ z, ρ (z &&& w) = ρ z &&& w
  have views (j) (m : j ∈ positions) : D (Lens.window j) := fun z => (l.comm _ m z).symm
  have xorI (a b c : Mask) (u : D a) (v : D b) (e : a ^^^ b = c) : D c := by
    intro z;rw [←e,show z &&& (a ^^^ b) = (z &&& a) ^^^ (z &&& b) by bv_decide,l.linear,u,v];bv_decide
  have andI (a b c : Mask) (u : D a) (v : D b) (e : a &&& b = c) : D c := by
    intro z;rw [←e,show z &&& (a &&& b) = (z &&& a) &&& b by bv_decide,v,u];bv_decide
  have t7 := andI _ _ (stripe 7) (views 0 (by decide)) (views 7 (by decide)) (by decide)
  have t0 := xorI _ _ (stripe 0) (views 0 (by decide)) t7 (by decide)
  have t1 := xorI _ _ (stripe 1) (views 1 (by decide)) (views 0 (by decide)) (by decide)
  have t2 := xorI _ _ (stripe 2) (views 2 (by decide)) t1 (by decide)
  have a := xorI _ _ (stripe 2 ^^^ stripe 3) (views 3 (by decide)) t7 (by decide)
  have t3 := xorI _ _ (stripe 3) a t2 (by decide)
  have t4 := xorI _ _ (stripe 4) (views 4 (by decide)) (views 3 (by decide)) (by decide)
  have t5 := xorI _ _ (stripe 5) (views 5 (by decide)) t4 (by decide)
  have t6 := xorI _ _ (stripe 6) (views 6 (by decide)) t5 (by decide)
  suffices D (stripe i) from this x
  have k : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 := by
    have := List.mem_range.mp s;omega
  rcases k with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> assumption

theorem nullSpan (l : Lin ρ) (kill : ∀ w ∈ M, ρ w.2 = 0) (h : Spanned M x) : ρ x = 0 :=
  h (fun z => ρ z = 0) ⟨l.zero,fun {a b} u v => by rw [l.linear,u,v];rfl⟩ kill

theorem publicCone (l : Lin ρ) (kill : ∀ w ∈ M, ρ w.2 = 0) :
    Admissible F ρ (clearCone F M) := by
  intro g m a _
  obtain ⟨i,s,y,u,z⟩ := a (val g) .here
  have eq := nullSpan l kill z
  rw [l.linear] at eq
  have same : ρ (val g) = ρ y := by bv_decide
  have k := slice l s y
  unfold localTo at u
  rw [u] at k
  exact ⟨by rw [same];exact laneOf s k.symm,
    .inl (fun _ e => a _ (.via e m (.inl rfl))),.inl (fun _ e => a _ (.via e m (.inr rfl)))⟩

theorem counted (l : Lin ρ) (kill : ∀ w ∈ M, ρ w.2 = 0) (k : removedBy F M g) :
    credit F ρ g := by
  obtain ⟨n,m⟩ := of_decide_eq_true k
  refine decide_eq_true ⟨n,?_⟩
  rcases m with (z|⟨y,u,z⟩)|z|z
  · exact .inl (.inl (nullSpan l kill z))
  · have eq := nullSpan l kill z
    rw [l.linear] at eq
    exact .inl (.inr ⟨y,u,by bv_decide⟩)
  · exact .inr (decide_eq_true ⟨n,.inl (nullSpan l kill z)⟩)
  exact .inr (decide_eq_true ⟨n,.inr (.inl (nullSpan l kill z))⟩)

theorem countExtra (l : Lin ρ) (kill : ∀ w ∈ M, ρ w.2 = 0) (g : Gate) :
    debit F ρ (clearCone F M) g - 1 ≤ extraBy F M g := by
  have cap : (needs F ρ (val g)).length ≤ (copies F M (val g)).length := by
    apply Flow.countMono
    intro i h
    obtain ⟨u,v⟩ := of_decide_eq_true h
    refine decide_eq_true ⟨u,?_⟩
    rintro ⟨d,a,b⟩
    have s : i ∈ positions := by rcases (show i = 1 ∨ i = 4 by simpa [dropHigh] using d) with rfl|rfl <;> decide
    have z := nullSpan l kill b
    rw [slice l s] at z
    exact v ⟨d,a,z⟩
  unfold debit extraBy
  split
  · omega
  rename_i neg
  have ns : val g ∉ stage F := fun y => neg (.inl (.inr ⟨_,y,rfl⟩))
  have no : ¬removedBy F M g := fun k => neg (of_decide_eq_true (counted l kill k)).2
  by_cases d : clearCone F M (val g) <;> simp [ns,no,d] <;> omega

/-- This bound depends only on the original masks and their dependencies.
    Neither a projected circuit nor a block classification is a hypothesis. -/
theorem countedBound (floor : Floor88) (p : Valid F) (r : Roster F M) :
    ∃ ρ, Lin ρ ∧ (∀ w ∈ M, ρ w.2 = 0) ∧
      88 + (F.filter (credit F ρ)).length ≤ F.length + 5*M.length + extraTotal F M := by
  obtain ⟨ρ,l,k,h⟩ := arbitrarySharing floor p r
  have y := h _ (publicCone l k)
  have b : residual F ρ (clearCone F M) ≤ extraTotal F M := by
    suffices ∀ G : List Gate, (G.map fun g => debit F ρ (clearCone F M) g - 1).sum ≤
        (G.map (extraBy F M)).sum from this F
    intro G;induction G with
    | nil => simp
    | cons g G ih =>
      simp only [List.map_cons,List.sum_cons]
      exact Nat.add_le_add (countExtra l k g) ih
  exact ⟨ρ,l,k,by omega⟩

theorem spanBound (floor : Floor88) (p : Valid F) (r : Roster F M) :
    88 + (F.filter (removedBy F M)).length ≤ F.length + 5*M.length + extraTotal F M := by
  obtain ⟨ρ,l,k,h⟩ := countedBound floor p r
  have a : (F.filter (removedBy F M)).length ≤ (F.filter (credit F ρ)).length :=
    Flow.countMono (fun _ => counted l k)
  omega

theorem waves {n : Nat} (floor : Floor88) (p : Valid F) (r : Roster F M)
    (save : ∀ ρ, Lin ρ → (∀ w ∈ M, ρ w.2 = 0) → n ≤ (F.filter (freeMap F ρ)).length) :
    88 + n ≤ F.length + 5*M.length + extraTotal F M := by
  obtain ⟨ρ,l,k,h⟩ := countedBound floor p r
  have a : (F.filter (freeMap F ρ)).length ≤ (F.filter (credit F ρ)).length :=
    Flow.countMono (fun _ c => decide_eq_true ⟨(of_decide_eq_true c).1,.inr c⟩)
  have := save _ l k;omega

/-- No assumption on what other stage masks are imported anywhere. -/
theorem oneMask (floor : Floor88) (p : Valid F) (fx : Foreign F X)
    (ts : t ∈ positions) (tn : t ≠ 7) (lx : localTo t X) :
    83 + (buyers F X).length ≤ F.length + extraTotal F [(t,X)] := by
  have r : Roster F [(t,X)] := by
    refine ⟨by simp,?_⟩
    intro w m;rw [List.mem_singleton.mp m]
    exact ⟨ts,tn,lx,RankEdit.Pair.present p fx,fx.1⟩
  have k := waves (n:=(buyers F X).length) floor p r
    (fun ρ _ d => buyerCost (ρ:=ρ) (d (t,X) (by simp)))
  simp only [List.length_cons,List.length_nil] at k;omega

theorem twoMasks (floor : Floor88) (p : Valid F) (fy : Foreign F Y) (fz : Foreign F Z)
    (us : u ∈ positions) (vs : v ∈ positions) (un : u ≠ 7) (vn : v ≠ 7)
    (uv : u ≠ v) (ly : localTo u Y) (lz : localTo v Z)
    (ry : TwoReaders F Y) (rz : TwoReaders F Z) :
    82 ≤ F.length + extraTotal F [(u,Y),(v,Z)] := by
  have r : Roster F [(u,Y),(v,Z)] := by
    refine ⟨by simp [uv],?_⟩
    intro w m;simp at m
    rcases m with rfl|rfl
    · exact ⟨us,un,ly,RankEdit.Pair.present p fy,fy.1⟩
    exact ⟨vs,vn,lz,RankEdit.Pair.present p fz,fz.1⟩
  have yz : Y ≠ Z := fun e => Triad.nonzero us ly fy.1 (other us vs uv (e.symm ▸ lz))
  have k := waves (n:=4) floor p r
    (fun _ l d => fourEither p fy fz yz ry rz l (d (u,Y) (by simp)) (d (v,Z) (by simp)))
  simp only [List.length_cons,List.length_nil] at k;omega

theorem threeMasks (floor : Floor88) (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (ts : t ∈ positions) (us : u ∈ positions) (vs : v ∈ positions)
    (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7) (tu : t ≠ u) (tv : t ≠ v) (uv : u ≠ v)
    (lx : localTo t X) (ly : localTo u Y) (lz : localTo v Z)
    (rx : TwoReaders F X) (ry : TwoReaders F Y) (rz : TwoReaders F Z) :
    78 ≤ F.length + extraTotal F [(t,X),(u,Y),(v,Z)] := by
  have r : Roster F [(t,X),(u,Y),(v,Z)] := by
    refine ⟨by simp [tu,tv,uv],?_⟩
    intro w m;simp at m
    rcases m with rfl|rfl|rfl
    · exact ⟨ts,tn,lx,RankEdit.Pair.present p ind.1,ind.1.1⟩
    · exact ⟨us,un,ly,RankEdit.Pair.present p ind.2.1,ind.2.1.1⟩
    exact ⟨vs,vn,lz,RankEdit.Pair.present p ind.2.2.1,ind.2.2.1.1⟩
  have k := waves (n:=5) floor p r
    (fun _ l d => saveFive p ind rx ry rz l (d (t,X) (by simp)) (d (u,Y) (by simp)) (d (v,Z) (by simp)))
  simp only [List.length_cons,List.length_nil] at k;omega

end
end MC.Cut.Strip.Fold.Triad.Drop
