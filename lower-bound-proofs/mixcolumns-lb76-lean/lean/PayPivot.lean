import PivotChain
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate} {I T : Word} {f : Mask → Mask}
theorem transferImage {I : Word} {f : Mask → Mask} (w : containsAll I L)
    (on : ∀ g ∈ L, ∀ x ∈ I, x = g.1 ∨ x = g.2 → f x ∈ T)
    (lin : ∀ g ∈ L, f (val g) = f g.1 ^^^ f g.2) :
    let R := (L.filter (liveImage T f)).map fun g => (f g.1, f g.2)
    containsAll T R ∧ ∀ x ∈ L.map val, f x ∈ R.map val ++ T := by
  induction L with
  | nil => exact ⟨trivial,by simp⟩
  | cons g L ih =>
    obtain ⟨a,b,t⟩ := w
    obtain ⟨u,d⟩ := ih t (fun j m => on j (List.mem_cons_of_mem _ m))
      (fun j m => lin j (List.mem_cons_of_mem _ m))
    have e : f (val g) = val (f g.1,f g.2) := lin g List.mem_cons_self
    have k (x) (h : x ∈ L.map val ++ I) (s : x = g.1 ∨ x = g.2) :
        f x ∈ ((L.filter (liveImage T f)).map fun g => (f g.1, f g.2)).map val ++ T :=
      (List.mem_append.mp h).elim (d x) (fun m => List.mem_append.mpr
        (.inr (on g List.mem_cons_self x m s)))
    have l := k _ a (.inl rfl)
    have r := k _ b (.inr rfl)
    dsimp only
    rw [List.filter_cons]
    split
    · rw [List.map_cons]
      refine ⟨⟨l,r,u⟩,?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl|q
      · exact List.mem_cons.mpr (.inl e)
      exact List.mem_cons_of_mem _ (d x q)
    rename_i skip
    refine ⟨u,?_⟩
    intro x m
    rcases List.mem_cons.mp m with rfl|q
    · by_cases z : f g.1 = 0
      · rw [e];simpa [val,z] using r
      by_cases y : f g.2 = 0
      · rw [e];simpa [val,y] using l
      exact List.mem_append.mpr (.inr (Classical.byContradiction (fun n =>
        skip (decide_eq_true ⟨z,y,n⟩))))
    exact d x q


/-- A single connected selected block with a free input erased must require
    at least two additional gates to realize that change. -/
theorem onePurchase (p : Least F) (q : r ∈ blocks) (s : 0 < bridges F (singleBlock r))
    (f : Mask → Mask) (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (fix : ∀ x, target (singleBlock r) x → f x = x)
    (pay : Gate) (left : pay.1 ∈ stage F) (right : pay.2 ∈ stage F)
    (src : ∀ x, port F (singleBlock r) x → f x ∈ val pay :: 0 :: stage F)
    (goal : ∀ x, target (singleBlock r) x → x ∈ free F (singleBlock r) →
       x ∈ val pay :: 0 :: stage F)
    (kill : ∃ x, port F (singleBlock r) x ∧ f x = 0) : False := by
  let B := singleBlock r
  let D := val pay :: (0:Mask) :: stage F
  let K := (remnant F B).filter (liveImage D f)
  let R := K.map (relabel f)
  let A := R ++ [pay]
  obtain ⟨run,t⟩ := (residualExact (F:=F) ⟨p.valid.ok,p.shortest⟩ B).1
  obtain ⟨v,m⟩ := transferImage run (f:=f) (T:=D)
    (fun g n x b a => src x ⟨b,g,n,a⟩) (fun g _ => lin _ _)
  have readyA : containsAll (0 :: stage F) A := by
    have ok : containsAll (0 :: stage F) [pay] :=
      ⟨List.mem_cons_of_mem _ left,List.mem_cons_of_mem _ right,trivial⟩
    exact ready ok v
  have off : Offers F B (fun _ => A) := by
    intro i _ e
    refine ⟨readyA,?_⟩
    intro j u b x d
    have dest : target B x := ⟨j,u,by rw [b];exact e,d⟩
    unfold A
    rw [List.map_append,List.append_assoc]
    rcases List.mem_append.mp (t j u (by rw [b]; exact e) d) with l|l
    · have h := m _ l
      rw [fix x dest] at h
      exact h
    exact List.mem_append.mpr (.inr (goal _ dest l))
  have z := strictCost p off (coupledOfBridge s)
  have y : blocks.filter B = [r] :=
    (show ∀ i ∈ blocks, blocks.filter (singleBlock i) = [i] by native_decide) r q
  rw [bill,y,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at z
  have k : K.length < (remnant F B).length := by
    obtain ⟨x,⟨_,g,d,e⟩,h⟩ := kill
    apply List.length_filter_lt_length_iff_exists.mpr
    refine ⟨g,d,fun n => ?_⟩
    obtain ⟨a,b,_⟩ := of_decide_eq_true n
    rcases e with rfl|rfl <;> contradiction
  have u := splitLength F B
  unfold A R alone at z
  rw [List.length_append,List.length_map,List.length_cons,List.length_nil] at z
  omega

theorem chargePivot (p : Least F) (q : r ∈ blocks) (w : Window (singleBlock r) M)
    (e : F.filter (across F whole (singleBlock r)) = [c,b,a])
    (d : ForcedChain F (singleBlock r) M a b c)
    (z : Mask) (pay : Gate) (sl : pay.1 ∈ stage F) (sr : pay.2 ∈ stage F)
    (m : z ∈ [val a,val b,val c])
    (f : ∀ x ∈ [val a,val b,val c,exterior M (val a)], x ^^^ z ∈ val pay :: 0 :: stage F) :
    ¬port F (singleBlock r) z := by
  intro bad
  let B := singleBlock r
  let t := exterior M (val a)
  obtain ⟨i,o,g⟩ := bitOff (M:=M) d.same.1 (by unfold exterior;bv_decide)
  have image (x) (v : x ∈ [val a,val b,val c,t]) :
      shearAt i z x = x ^^^ z := by
    have h : exterior M x = t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at v
      rcases v with rfl|rfl|rfl|rfl
      · rfl
      · exact d.same.2.1
      · exact d.same.2.2
      unfold t exterior;bv_decide
    have j : (exterior M x).getLsbD i := h.symm ▸ o
    simp [exterior,g] at j
    rw [shearAt,if_pos j]
  have paid (j : Gate) (y : j ∈ F) (u : across F whole B j) :
      shearAt i z (val j) ∈ val pay :: 0 :: stage F := by
    have v : j ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨y,u⟩
    have k : val j ∈ [val a,val b,val c,t] := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at v
      rcases v with rfl|rfl|rfl <;> simp
    rw [image _ k];exact f _ k
  have fix (x) (h : target B x) : shearAt i z x = x := shearFixed g (w.outputs _ h) _
  refine onePurchase p q (by simp [bridges,e]) (shearAt i z) (shearAdd i z) fix pay sl sr ?_ ?_ ?_
  · intro x k
    by_cases l : x ∈ 0 :: stage F
    · by_cases n : x &&& M = x
      · rw [shearFixed g n];exact List.mem_cons_of_mem _ l
      have u : x ∈ [val a,val b,val c,t] := by rw [d.only x ⟨k,l,n⟩];simp [t]
      rw [image _ u];exact f _ u
    obtain ⟨j,y,rfl,u⟩ := sharedSource p B x k.1 k.2 l
    exact paid j y u
  · intro x k l
    by_cases n : x ∈ 0 :: stage F
    · exact List.mem_cons_of_mem _ n
    obtain ⟨j,y,rfl,u⟩ := acrossGoal p.valid k l n
    rw [←fix _ k];exact paid j y u
  refine ⟨z,bad,?_⟩
  have u : z ∈ [val a,val b,val c,t] := by simp at m ⊢;grind
  rw [image z u];bv_decide

end
end MC.Cut.Strip.Fold.Triad.Core
