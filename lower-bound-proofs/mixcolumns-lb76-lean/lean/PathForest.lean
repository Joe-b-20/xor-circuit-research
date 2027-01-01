import PathMove
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
def forest (R : Word) : List Gate → Prop
  | [] => True
  | g::G => key (val g) = key (tail g) ∧ val g ^^^ tail g = edge g ∧
       tail g ∈ G.map val ++ R ∧ forest R G

/-- For paired requests pushed back through a forest, the only new
    signatures arise where paths meet. Once three endpoint tokens remain
    every nonzero signature that can arise is already present. -/
theorem traceWith {P : List (Nib × Mask) → Prop} (init : P T)
    (step : ∀ g ∈ I, ∀ S, P S → P (moved (val g) (tail g) S) ∧
      ∀ X, P X → P ((hit (val g) S,edge g)::X))
    (emp : P []) (f : forest R I) (n : (R.map key).Nodup)
    (w : supported T (I.map val ++ R)) (b : balanced T)
    (m : mass T = 0) (h : known T U) :
    ∃ L V, L.map Prod.snd = I.map edge ∧
      (∀ k, single k → subsum L k = subsum T k) ∧
      V.length ≤ U.length + (T.length - 3) ∧ U ⊆ V ∧ known L V ∧ P L := by
  induction I generalizing T U with
  | nil =>
    have sw : supported T R := w
    exact ⟨[],U,rfl,fun _ o => (vanish n sw b o).symm,Nat.le_add_right _ _,
      List.Subset.refl _,(fun _ a => (List.not_mem_nil a).elim),emp⟩
  | cons g G ih =>
    obtain ⟨e,a,c,f'⟩ := f
    let S := moved (val g) (tail g) T
    have w' : supported S (G.map val ++ R) := by
      intro q j
      have z : q ∈ rest (val g) T → q.2 ∈ G.map val ++ R := by
        intro u
        obtain ⟨t,v⟩ := List.mem_filter.mp u
        exact (List.mem_cons.mp (w _ t)).resolve_left (bne_iff_ne.mp v)
      unfold S moved at j;split at j
      · exact z j
      rcases List.mem_cons.mp j with rfl|t
      · exact c
      exact z t
    have b' : balanced S := by
      intro x
      unfold S
      rw [moveRead (by rw [e])]
      exact b _
    have m' : mass S = 0 := by
      unfold mass S
      rw [moveRead (x:=val g) (y:=tail g) (b:=fun _ => true) rfl]
      exact m
    obtain ⟨V,u,hs,ch,l⟩ := moveStep (val g) (tail g) m h
    obtain ⟨i1,i2⟩ := step g List.mem_cons_self T init
    have ss := fun g m => step g (List.mem_cons_of_mem _ (show g ∈ G from m))
    obtain ⟨L,D,d,t,z,sub,r,i3⟩ := ih i1 ss f' w' b' m' hs
    refine ⟨(hit (val g) T,edge g)::L,D,?_,?_,Nat.le_trans z l,List.Subset.trans u sub,?_,i2 _ i3⟩
    · simp only [List.map_cons,d]
    · intro k o
      rw [subsum_cons,t k o,moveSub o (val g) (tail g) T,a]
    intro i j
    rcases List.mem_cons.mp j with rfl|v
    · exact ch.imp_right (fun w => sub w)
    exact r _ v

theorem tracePaths (f : forest R I) (n : (R.map key).Nodup)
    (w : supported T (I.map val ++ R)) (b : balanced T)
    (m : mass T = 0) (h : known T U) :
    ∃ L V, L.map Prod.snd = I.map edge ∧
      (∀ k, single k → subsum L k = subsum T k) ∧
      V.length ≤ U.length + (T.length - 3) ∧ U ⊆ V ∧ known L V := by
  obtain ⟨L,V,d,t,z,u,r,_⟩ := traceWith (P:=fun _ => True) trivial
    (fun _ _ _ _ => ⟨trivial,fun _ _ => trivial⟩) trivial f n w b m h
  exact ⟨L,V,d,t,z,u,r⟩

def base (F : List Gate) := (F.filter (fun g => !quiet (val g) && !incoming g)).map val ++
    inputs.filter (fun x => !quiet x)

theorem locate (m : x ∈ wires F) (u : quiet x ≠ true) :
    x ∈ (F.filter incoming).map val ++ base F := by
  rcases List.mem_append.mp m with a|a
  · obtain ⟨g,h,rfl⟩ := List.mem_map.mp a
    by_cases t : incoming g
    · exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,t⟩))
    exact List.mem_append_right _ (List.mem_append_left _
      (List.mem_map_of_mem (List.mem_filter.mpr ⟨h,by simp [t,u]⟩)))
  exact List.mem_append_right _ (List.mem_append_right _ (List.mem_filter.mpr ⟨a,by simp [u]⟩))

theorem keyZero (x : Mask) : quiet x = true ↔ key x = 0 := by
  simp only [quiet,Triple.act,Triple.high,key,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq]
  bv_decide

theorem keyAdd (x y : Mask) : key (x ^^^ y) = key x ^^^ key y := by unfold key;bv_decide

theorem edgeData (m : incoming g) : key (val g) = key (tail g) ∧
    val g ^^^ tail g = edge g ∧ quiet (tail g) ≠ true := by
  have a := Bool.and_eq_true_iff.mp m
  have b := Bool.or_eq_true_iff.mp a.2
  have z : key (val g) ≠ 0 := fun e => by have := (keyZero _).mpr e; simp [this] at a
  unfold tail edge
  split <;> rename_i t <;> simp only [ne_eq,keyZero,val,keyAdd] at t b z ⊢ <;> bv_decide

theorem circuitForest (wf : wellFormed F) (sub : base F ⊆ R) : forest R (F.filter incoming) := by
  induction F with
  | nil => trivial
  | cons g G ih =>
    obtain ⟨⟨a,b⟩,c⟩ := wf_cons.mp wf
    have s : base G ⊆ R := by
      apply List.Subset.trans _ sub
      unfold base
      rw [List.filter_cons]
      split
      · exact List.subset_cons_of_subset _ (List.Subset.refl _)
      exact List.Subset.refl _
    rw [List.filter_cons];split
    · rename_i t
      obtain ⟨e,r,u⟩ := edgeData t
      refine ⟨e,r,?_,ih c s⟩
      have k : tail g ∈ wires G := by unfold tail;split <;> assumption
      exact List.mem_append.mpr ((List.mem_append.mp (locate k u)).imp_right (fun q => s q))
    exact ih c s
end MC.Cut.Strip.Fold.Triad.Exterior
