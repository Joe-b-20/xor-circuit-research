import ReadBirth
import AuxQuiet
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum chosen single hit known cheap atX)
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

private theorem backwards (p : Valid F) (u : g ∈ F)
    (e : Exterior.early F L) : Exterior.early F (pushBoth g L) := by
  have mk (x : Mask) (t : stamp F x < stamp F (val g))
      (R : List (Nib × Mask)) (r : Exterior.early F R) :
      Exterior.early F ((hit (val g) L, x)::R) := by
    intro a m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨Exterior.beforeEdge _ _ t (fun _ v => (e _ v).1),
        Exterior.beforeEdge _ _ t (fun _ v => (e _ v).2.1),
        Exterior.beforeEdge _ _ t (fun _ v => (e _ v).2.2.1),
        Exterior.beforeEdge _ _ t (fun _ v => (e _ v).2.2.2)⟩
    exact r _ m
  obtain ⟨a,b⟩ := stampEarly p.ok.1 p.fr u
  exact mk _ a _ (mk _ b _ (fun _ m => e _ (List.mem_filter.mp m).1))

private theorem preservesSpan (g : Gate) (L : List (Nib × Mask)) :
    L.map Prod.snd ⊆ sums ((pushBoth g L).map Prod.snd) := by
  intro x m
  obtain ⟨v,h,rfl⟩ := List.mem_map.mp m
  by_cases d : v.2 = val g
  · rw [d,val]
    apply Innovations.add <;> apply sumsContains
    · exact List.mem_cons_self
    exact List.mem_cons_of_mem _ List.mem_cons_self
  exact sumsContains (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_map_of_mem
    (List.mem_filter.mpr ⟨h,bne_iff_ne.mpr d⟩))))

def available (G : List Gate) (L : List (Nib × Mask)) :=
  ∀ a ∈ L, Triple.quiet a.2 ∧
    (a.2 ∈ wires G ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0)


private theorem paidPush (m : val g ∈ L.map Prod.snd) (h : L.map Prod.fst ⊆ U) :
    ∃ V : List Nib, (pushBoth g L).map Prod.fst ⊆ V ++ U ∧
      (pushBoth g L).length + V.length ≤ L.length + 1 ∧ V.length ≤ 1 ∧
      ((L.map Prod.snd).Nodup → V.length = 0) := by
  have perm : ((atX (val g) L) ++ (Exterior.rest (val g) L)).Perm L :=
    List.filter_append_perm (fun a : Nib × Mask => a.2 == val g) L
  have eq := perm.length_eq
  rw [List.length_append] at eq
  have pos : 0 < (atX (val g) L).length := by
    obtain ⟨a,u,v⟩ := List.mem_map.mp m
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨u,beq_iff_eq.mpr v⟩)
  have transfer (V) (t : hit (val g) L ∈ V ++ U) :
      (pushBoth g L).map Prod.fst ⊆ V ++ U := by
    intro v wh
    obtain ⟨a,w,rfl⟩ := List.mem_map.mp wh
    rcases List.mem_cons.mp w with rfl|w
    · exact t
    rcases List.mem_cons.mp w with rfl|w
    · exact t
    exact List.mem_append.mpr (.inr (h (List.mem_map_of_mem (List.mem_filter.mp w).1)))
  have len : (pushBoth g L).length = (Exterior.rest (val g) L).length + 2 := rfl
  cases b : atX (val g) L with
  | nil => simp [b] at pos
  | cons a T =>
    have ma : a ∈ atX (val g) L := by simp [b]
    cases T with
    | nil =>
      refine ⟨[], transfer [] ?_,?_,by decide,fun _ => rfl⟩
      · rw [←Exterior.massHit,b]
        have k := h (List.mem_map_of_mem (f:=Prod.fst) (List.mem_filter.mp ma).1)
        cases a
        simpa [Exterior.mass,Exterior.observe] using k
      rw [b,List.length_cons,List.length_nil] at eq
      rw [List.length_nil];omega
    | cons u T =>
      refine ⟨[hit (val g) L], transfer _ List.mem_cons_self,?_,by simp,?_⟩
      · rw [b,List.length_cons,List.length_cons] at eq
        rw [List.length_cons,List.length_nil];omega
      intro nd
      have mu : u ∈ atX (val g) L := by simp [b]
      have d : ((atX (val g) L).map Prod.snd).Nodup :=
        (List.Sublist.map Prod.snd (List.filter_sublist (l:=L) (p:=fun a : Nib × Mask => a.2 == val g))).nodup nd
      rw [b,List.map_cons,List.map_cons] at d
      have e := (beq_iff_eq.mp (List.mem_filter.mp ma).2).trans
        (beq_iff_eq.mp (List.mem_filter.mp mu).2).symm
      exact False.elim ((List.nodup_cons.mp d).1 (List.mem_cons.mpr (.inl e)))

theorem expandAux (p : Valid F) (sp : quietAux F)
    (sub : G ⊆ F) (wf : wellFormed G) (w : available G L)
    (e : Exterior.early F L) (k : L.map Prod.fst ⊆ U) (r : priorReads F L) :
    ∃ T V, (∀ a ∈ T, a.2 ∈ inputs ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) ∧
      Exterior.early F T ∧ T.map Prod.fst ⊆ V ++ U ∧
      (∀ i, Exterior.single i → Exterior.subsum T i = Exterior.subsum L i) ∧
      T.length + V.length ≤ L.length + (G.filter aux2).length ∧
      L.map Prod.snd ⊆ sums (T.map Prod.snd) ∧ priorReads F T ∧
      V.length ≤ (G.filter aux2).length ∧
      ((L.map Prod.snd).Nodup → (G.filter aux2).length ≤ 1 → V.length = 0) := by
  induction G generalizing L U with
  | nil =>
    exact ⟨L,[],fun _ m => (w _ m).2,e,k,fun _ _ => rfl,Nat.le_refl _,fun _ v => sumsContains v,
      r,Nat.le_refl _,fun _ _ => rfl⟩
  | cons g G ih =>
    obtain ⟨sg,st⟩ := List.cons_subset.mp sub
    obtain ⟨⟨pl,pr⟩,wt⟩ := wf_cons.mp wf
    have tail (a) (m : a ∈ L) (d : a.2 ≠ val g) :
        Triple.quiet a.2 ∧
        (a.2 ∈ wires G ∨ a.2 ∈ primary (col 2) ∨ a.2 &&& in12 = 0) := by
      obtain ⟨q,v⟩ := w a m
      exact ⟨q,v.imp_left (fun j => (List.mem_cons.mp j).resolve_left d)⟩
    by_cases good : aux2 g ∧ val g ∈ L.map Prod.snd
    · obtain ⟨b,m⟩ := good
      obtain ⟨lf,rt⟩ := sp _ (List.mem_filter.mpr ⟨sg,b⟩)
      have tr : available G (pushBoth g L) := by
        intro a v
        rcases List.mem_cons.mp v with rfl|v
        · exact ⟨lf,.inl pl⟩
        rcases List.mem_cons.mp v with rfl|v
        · exact ⟨rt,.inl pr⟩
        obtain ⟨j,f⟩ := List.mem_filter.mp v
        exact tail a j (bne_iff_ne.mp f)
      obtain ⟨V,q,z,t,d⟩ := paidPush m k
      obtain ⟨T,D,A,B,C,Q,Z,Y,H,N,_⟩ := ih st wt tr (backwards p sg e) q (pushPrior p sg r)
      rw [List.filter_cons,if_pos b,List.length_cons]
      refine ⟨T,D ++ V,A,B,?_,fun i o => (Q i o).trans (pushEq _ i o),?_,?_,H,?_,?_⟩
      · rwa [List.append_assoc]
      · rw [List.length_append];omega
      · exact List.Subset.trans (preservesSpan g L) (Innovations.included (fun _ h => Y h))
      · rw [List.length_append];omega
      intro nd cap
      rw [List.length_append,d nd];omega
    have tr : available G L := by
      intro a m
      by_cases d : a.2 = val g
      · have q := (w _ m).1
        refine ⟨q,?_⟩
        by_cases t : a.2 ∈ primary (col 2)
        · exact .inr (.inl t)
        by_cases z : a.2 &&& in12 = 0
        · exact .inr (.inr z)
        exfalso;apply good
        refine ⟨?_,List.mem_map.mpr ⟨a,m,d⟩⟩
        unfold aux2;rw [← d];simp [q,t];exact z
      exact tail a m d
    obtain ⟨T,V,A,B,C,Q,Z,Y,H,N,R⟩ := ih st wt tr e k r
    have le : (G.filter aux2).length ≤ ((g::G).filter aux2).length :=
      by rw [List.filter_cons];split <;> simp
    exact ⟨T,V,A,B,C,Q,by omega,Y,H,by omega,fun nd cap => R nd (by omega)⟩

theorem expandedReads (p : Valid F) (sp : quietAux F)
    (out : primary (col 2) ⊆ (exits2 F).map val)
    (eq : L.map Prod.snd = Exterior.labels F) (e : Exterior.early F L)
    (k : L.map Prod.fst ⊆ U) :
    ∃ T V, Exterior.early F T ∧ T.map Prod.fst ⊆ V ++ U ∧
      (∀ i, reads (atBit T i) = reads (atBit L i)) ∧
      15 + (readMisses T (V ++ U)).length + (pastRows T).length + V.length ≤
        (F.filter Seventh.incoming).length + (F.filter aux2).length ∧
      V.length ≤ (F.filter aux2).length ∧
      ((F.filter Seventh.incoming).length = 15 → (F.filter aux2).length ≤ 1 → V.length = 0) := by
  have w : available F L := by
    intro a m
    obtain ⟨x,y⟩ := labelQuiet p (by rw [←eq];exact List.mem_map_of_mem m)
    exact ⟨y,.inl x⟩
  obtain ⟨T,V,W,E,K,Q,Z,Y,H,N,R⟩ := expandAux p sp (List.Subset.refl F) p.ok.1 w e k (rawPrior p out eq)
  rw [eq] at Y R
  have size := congrArg List.length eq
  rw [Exterior.labels,List.length_map,List.length_map] at size
  have a := sevenOutside p W Y
  have b := allAxes (pureIn W)
  have c := elems T
  have d := coveredReadLower (priorPure H) K
  exact ⟨T,V,E,K,sameReads Q,by omega,N,fun num => R (srcND (Exterior.safeLabels p out num).1)⟩

#print axioms expandedReads
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
