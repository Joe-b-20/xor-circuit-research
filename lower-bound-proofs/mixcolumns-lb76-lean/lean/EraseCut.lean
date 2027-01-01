import TripleShape
import JointView
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate} {I T : Word} {f : Mask → Mask}

def relabel (f : Mask → Mask) (g : Gate) := (f g.1,f g.2)
def exclusive (F : List Gate) (B : Nat → Bool) (g : Gate) :=
  !wanted F (complement B) g

theorem mapSources (run : containsAll I L)
    (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (on : ∀ g ∈ L, ∀ x ∈ I, x = g.1 ∨ x = g.2 → f x ∈ T) :
    containsAll T (L.map (relabel f)) ∧ ∀ x ∈ L.map val, f x ∈ (L.map (relabel f)).map val := by
  induction L with
  | nil => exact ⟨trivial,by simp⟩
  | cons g G ih =>
    obtain ⟨a,b,t⟩ := run
    obtain ⟨u,d⟩ := ih t (fun j m => on j (List.mem_cons_of_mem _ m))
    have e : f (val g) = val (relabel f g) := lin _ _
    have k (x) (h : x ∈ G.map val ++ I) (s : x = g.1 ∨ x = g.2) :
        f x ∈ (G.map (relabel f)).map val ++ T :=
      List.mem_append.mpr ((List.mem_append.mp h).imp (d x) (fun m => on g List.mem_cons_self x m s))
    refine ⟨⟨k _ a (.inl rfl),k _ b (.inr rfl),u⟩,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|q
    · exact List.mem_cons.mpr (.inl e)
    exact List.mem_cons_of_mem _ (d x q)

theorem keepPort (_p : Valid F) (m : g ∈ F) (n : ¬ exclusive F B g) : val g ∈ free F B := by
  have h : wanted F (complement B) g := by simpa [exclusive] using n
  exact List.mem_append.mpr (.inl (List.mem_map_of_mem (List.mem_filter.mpr ⟨m,h⟩)))

theorem sliced (p : Valid F) (_m : r ∈ blocks) (B : Nat → Bool) :
    containsAll (free F B) ((cone F r).filter (exclusive F B)) ∧
    ∀ i ∈ positions, block i = r → primary (col i) ⊆
      ((cone F r).filter (exclusive F B)).map val ++ free F B := by
  obtain ⟨w,a⟩ := coneOK p r
  have u := (outsideOK p B).2.1
  have t : containsAll (free F B) ((cone F r).map id) := by
    rw [List.map_id]; exact Bundle.monoRun w u
  have j := reuseList id (exclusive F B) t (fun g h => keepPort p (List.mem_filter.mp h).1)
  simp only [List.map_id] at j
  refine ⟨j.1,?_⟩
  intro i s e x v
  exact j.2 (List.mem_append.mpr ((List.mem_append.mp (a _ s e v)).imp_right (fun h => u h)))

theorem slicedSub (F : List Gate) (r : Nat) (B : Nat → Bool) :
    (cone F r).filter (exclusive F B) ⊆ remnant F B := by
  intro g m
  obtain ⟨a,b⟩ := List.mem_filter.mp m
  exact List.mem_filter.mpr ⟨(List.mem_filter.mp a).1,b⟩

theorem acrossGoal (p : Valid F) (u : target B x) (m : x ∈ free F B)
    (n : x ∉ 0 :: stage F) : ∃ g ∈ F, val g = x ∧ across F whole B g := by
  have v : x ∉ stage F := fun h => n (List.mem_cons_of_mem _ h)
  rcases List.mem_append.mp m with h|h
  · obtain ⟨g,k,rfl⟩ := List.mem_map.mp h
    obtain ⟨i,s,b,a⟩ := u
    obtain ⟨o,y⟩ := List.mem_filter.mp k
    exact ⟨g,o,rfl,acrossIff.mpr ⟨v,⟨i,s,b,_,a,.here⟩,(of_decide_eq_true y).resolve_left v⟩⟩
  exact (n (List.mem_cons.mpr ((List.mem_cons.mp h).imp_right (fun z => (stageInfo p.fr).1 z)))).elim

def slices (F : List Gate) (B : Nat → Bool) (f : Mask → Mask) (i : Nat) :=
  ((cone F i).filter (exclusive F B)).map (relabel f)

theorem strictSliceBill (s : 0 < bridges F B) (f : Mask → Mask) :
    bill B (slices F B f) < bill B (cone F) := by
  obtain ⟨g,m⟩ := List.exists_mem_of_length_pos s
  obtain ⟨q,a⟩ := List.mem_filter.mp m
  obtain ⟨n,⟨i,h,t,k⟩,v⟩ := acrossIff.mp a
  have r : block i ∈ blocks.filter B := List.mem_filter.mpr ⟨blockMem h,t⟩
  have y : g ∈ cone F (block i) := List.mem_filter.mpr ⟨q,decide_eq_true ⟨n,i,h,by simp,k⟩⟩
  have d : ¬exclusive F B g := by
    have e : wanted F (complement B) g := decide_eq_true (.inr v)
    simp [exclusive,e]
  have z : (slices F B f (block i)).length < (cone F (block i)).length := by
    rw [slices,List.length_map]
    exact List.length_filter_lt_length_iff_exists.mpr ⟨g,y,d⟩
  have low (j) : (slices F B f j).length ≤ (cone F j).length := by
    rw [slices,List.length_map];exact List.length_filter_le _ _
  suffices ∀ l : List Nat,
      (l.map fun j => (slices F B f j).length).sum + (if block i ∈ l then 1 else 0) ≤
        (l.map fun j => (cone F j).length).sum by
    have u := this (blocks.filter B)
    rw [if_pos r] at u
    exact u
  intro l
  induction l with
  | nil => simp
  | cons j l ih =>
    have := low j
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    by_cases e : block i = j
    · subst j;rw [if_pos List.mem_cons_self];omega
    simp only [List.mem_cons,e,false_or];omega

/-- If the two sides genuinely share, a relabeling fixing the targets
    cannot send all cut inputs into zero and the common stage. -/
theorem noEraseCut (p : Least F) (s : 0 < bridges F B) (f : Mask → Mask)
    (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (fix : ∀ x, target B x → f x = x)
    (on : ∀ x, port F B x → x ∈ 0 :: stage F → f x ∈ 0 :: stage F)
    (shared : ∀ g ∈ F, across F whole B g → f (val g) ∈ 0 :: stage F) : False := by
  have cut (x) (m : port F B x) : f x ∈ 0 :: stage F := by
    by_cases t : x ∈ 0 :: stage F
    · exact on x m t
    obtain ⟨g,a,rfl,h⟩ := sharedSource p B x m.1 m.2 t
    exact shared g a h
  have w : Offers F B (slices F B f) := by
    intro i h t
    obtain ⟨y,z⟩ := sliced p.valid h B
    obtain ⟨q,a⟩ := mapSources y lin (T:=0 :: stage F) (fun g o x v d =>
      cut x ⟨v,g,slicedSub _ _ _ o,d⟩)
    refine ⟨q,?_⟩
    intro j u e x k
    have dest : target B x := ⟨j,u,by rw [e];exact t,k⟩
    rcases List.mem_append.mp (z j u e k) with l|l
    · exact List.mem_append.mpr (.inl (by rw [←fix x dest];exact a _ l))
    apply List.mem_append.mpr;right
    apply Classical.byContradiction;intro n
    obtain ⟨g,r,rfl,b⟩ := acrossGoal p.valid dest l n
    exact n ((fix _ dest) ▸ shared _ r b)
  let R := (remnant F B).map (relabel f)
  have run : containsAll (free F B) R := by
    have q : Minimum F := ⟨p.valid.ok,p.shortest⟩
    exact (mapSources (residualExact q B).1.1 lin (T:=free F B)
      (fun g m x v d => (outsideOK p.valid B).2.1 (cut x ⟨v,g,m,d⟩))).1
  have sub (i) (_ : i ∈ blocks) (_ : B i) : slices F B f i ⊆ R ++ outside F B :=
    fun _ o => List.mem_append.mpr (.inl (List.map_subset _ (slicedSub _ _ _) o))
  have u : R.length ≤ alone F B := by
    unfold R alone
    rw [List.length_map];have := splitLength F B;omega
  exact Nat.not_lt_of_ge (familyExchange p w run sub u) (strictSliceBill s f)

#print axioms noEraseCut
end
end MC.Cut.Strip.Fold.Triad.Core
