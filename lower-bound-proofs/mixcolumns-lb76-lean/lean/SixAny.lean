import StageSigns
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

private theorem sumsSublist {A B : Word} (s : A.Sublist B) : (sums A).Sublist (sums B) := by
  induction s with
  | slnil => exact List.Sublist.refl _
  | @cons a b y t ih =>
    rw [Innovations.sums]
    exact ih.trans (List.sublist_append_left _ _)
  | @cons₂ a b y t ih =>
    rw [Innovations.sums,Innovations.sums]
    exact ih.append (ih.map _)

private theorem sumsLocal (h : ∀ x ∈ W, x &&& in12 = x) (m : x ∈ sums W) :
    x &&& in12 = x := by
  induction W generalizing x with
  | nil => simp [Innovations.sums] at m;rw [m];simp
  | cons a W ih =>
    have s := h _ List.mem_cons_self
    have d {z} (m : z ∈ sums W) := ih (x:=z) (fun y k => h _ (List.mem_cons_of_mem _ k)) m
    rcases List.mem_append.mp m with e|e
    · exact d e
    obtain ⟨y,k,rfl⟩ := List.mem_map.mp e
    have := d k;bv_decide

private theorem localLength (h : ∀ x ∈ W, x &&& in12 = x) (u : W.Nodup) :
    W.length ≤ 256 := by
  have n : (W.map image).Nodup := by
    induction W with
    | nil => simp
    | cons a W ih =>
      obtain ⟨k,t⟩ := List.nodup_cons.mp u
      rw [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih (fun y d => h _ (List.mem_cons_of_mem _ d)) t⟩
      intro m;obtain ⟨x,q,r⟩ := List.mem_map.mp m
      have b := h a List.mem_cons_self
      have c := h x (List.mem_cons_of_mem _ q)
      have eq : x = a := by unfold image nib at r;unfold in12 stripe at b c;bv_decide
      exact k (eq ▸ q)
  have inc : W.map image ⊆ (List.range 256).map (BitVec.ofNat 8) := by
    intro x _
    exact List.mem_map.mpr ⟨x.toNat,List.mem_range.mpr x.isLt,by simp⟩
  have d := subLen n inc
  rw [List.length_map,List.length_map,List.length_range] at d;exact d

theorem eightLabels (p : Valid F)
    (w : ∀ a ∈ L, a.2 ∈ stage F ∨ nib 1 a.2 = 0 ∧ nib 2 a.2 = 0)
    (h : (sums (L.map Prod.snd)).Nodup) : (L.filter touching1or2).length ≤ 8 := by
  have s : (L.filter touching1or2).Sublist L := List.filter_sublist
  have n := (sumsSublist (s.map Prod.snd)).nodup h
  have u : ∀ x ∈ (L.filter touching1or2).map Prod.snd, x &&& in12 = x := by
    intro x m
    obtain ⟨a,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,b⟩ := List.mem_filter.mp l
    have t := bne_iff_ne.mp b
    rcases w _ k with d|⟨d,e⟩
    · exact localHot p d t
    unfold in12 stripe at t;unfold nib at d e;bv_decide
  have b := localLength (fun _ m => sumsLocal u m) n
  rw [Innovations.sumsize,List.length_map] at b
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (show 2 ^ _ ≤ 2 ^ 8 from b)

theorem cleanLabel (p : Valid F) (cl : Clean F [5,6,7]) (z : (spare F).length = 0)
    (a : x ∈ wires F) (q : Triple.quiet x) (o : x ∉ primary (col 2)) :
    x ∈ stage F ∨ nib 1 x = 0 ∧ nib 2 x = 0 := by
  by_cases b : x ∈ stage F
  · exact .inl b
  by_cases y : x &&& stripe 1 = 0 ∧ x &&& stripe 2 = 0
  · right;unfold stripe at y;unfold nib;bv_decide
  have t : x ∉ inputs := fun s => b ((stageInfo p.fr).1 s)
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp a).resolve_right t)
  have e : g ∈ spare F := by
    apply List.mem_filter.mpr;refine ⟨k,decide_eq_true ?_⟩
    simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
    refine ⟨?_,by simp [q.1],by simp [Triple.stray,q.2],o⟩
    rintro (j|⟨j,f,d⟩)
    · contradiction
    have t := Physical.inside p (by decide) cl k f d
    have t' : Lens.window j &&& stripe 1 = 0 ∧ Lens.window j &&& stripe 2 = 0 := by
      simp at f;rcases f with rfl|rfl|rfl <;> decide
    unfold seeAt at t;bv_decide
  have := List.length_pos_of_mem e;omega

theorem sixAny (p : Valid F) (l : F.length ≤ 76) (s : affected F ⊆ [0,2,3])
    (r : 2 ≤ Joint.paid F 1 + Joint.paid F 2 + (if Joint.paid F 4 = 0 then 0 else 1))
    (w : ∀ a ∈ L, a.2 ∈ wires F ∧ Triple.quiet a.2 ∧ a.2 ∉ primary (col 2))
    (h : (sums (L.map Prod.snd)).Nodup)
    (a : subsum L 1 = row 2) (b : subsum L 2 = row 10)
    (c : subsum L 4 = row 18) (d : subsum L 8 = row 26)
    (lu : U.length ≤ 5) (e : ∀ a ∈ L, a.1 ∈ [0,1,2,4,8] ∨ a.1 ∈ U) : False := by
  have cl := cleanOf F (by decide : [5,6,7] ⊆ positions) s (by decide)
  have z := (tightAny p l s r).1
  have g : ∀ a ∈ L, a.2 ∈ stage F ∨ nib 1 a.2 = 0 ∧ nib 2 a.2 = 0 := by
    intro t m;obtain ⟨x,y,v⟩ := w t m
    exact cleanLabel p cl z x y v
  have m := eightLabels p g h
  have k := (rankRise p cl l).2.1
  have f : (bank F).length = Joint.paid F 1 + Joint.paid F 2 + (spare F).length := by
    unfold bank Joint.paid
    simp only [List.length_map,List.length_append]
  exact budgetSigns p g (U:=U) (by omega) e a b c d

end
end MC.Cut.Strip.Fold.Triad.TwoHoles
