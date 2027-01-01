import SupplyFloor
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
set_option maxHeartbeats 6000000
set_option maxRecDepth 12000
variable {G D : List Gate} {I J : Word} {A B : Board}
theorem follow (wf : containsAll I G) (on : primary A ⊆ G.map val ++ I)
    (run : containsAll J D) (out : side A ⊆ D.map val ++ J) :
    ∃ B E, Factor I J A B E ∧ E.length + B.length ≤ G.length + D.length + A.length ∧
    (E.length + B.length = G.length + D.length + A.length →
      containsAll (primary B) G ∧ primary A ⊆ G.map val ++ primary B) := by
  induction G generalizing A D with
  | nil => exact ⟨A,D,⟨fun _ => rfl,on,run,out⟩,by simp,fun _ => ⟨True.intro,List.Subset.refl _⟩⟩
  | cons g G ih =>
    obtain ⟨a,b,w⟩ := wf
    obtain ⟨xs,Q,h,r⟩ := divide (val g) A
    have l := h.length_eq
    rw [List.length_append,bundle,List.length_map] at l
    have u : primary Q ⊆ G.map val ++ I := by
      intro x m
      obtain ⟨p,t,rfl⟩ := List.mem_map.mp m
      have j := on (List.mem_map_of_mem (f:=Prod.fst) (h.mem_iff.mpr (List.mem_append.mpr (.inr t))))
      exact (List.mem_cons.mp j).resolve_left (r p t)
    have z : side (bundle (val g) xs ++ Q) ⊆ D.map val ++ J :=
      (h.map Prod.snd).symm.subset.trans out
    by_cases k : 0 < xs.length
    · obtain ⟨y,E,m,e,o,d,_⟩ := group z run k
      obtain ⟨B,H,f,n,hyp⟩ := ih (A:=(g.1,y)::(g.2,y)::Q) (D:=E) w
        (List.cons_subset.mpr ⟨a,List.cons_subset.mpr ⟨b,u⟩⟩) e
        (List.cons_subset.mpr ⟨(List.cons_subset.mp o).1,o⟩)
      refine ⟨B,H,⟨fun i => ((permute h).matrix i).trans ((m i).trans
        (((MC.Reverse.separate g.1 g.2 y Q).matrix i).trans (f.mat i))),f.src,f.run,f.out⟩,?_,?_⟩
      simp only [List.length_cons] at n ⊢;omega
      intro eq
      obtain ⟨wf',on'⟩ := hyp (by simp only [List.length_cons] at n eq ⊢;omega)
      obtain ⟨a',w'⟩ := List.cons_subset.mp on'
      obtain ⟨b',r'⟩ := List.cons_subset.mp w'
      refine ⟨⟨a',b',wf'⟩,?_⟩
      intro x m
      have s := (h.map Prod.fst).subset m
      rw [List.map_append] at s
      rcases List.mem_append.mp s with s|s
      · obtain ⟨p,j,rfl⟩ := List.mem_map.mp s
        obtain ⟨v,_,rfl⟩ := List.mem_map.mp j
        exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (r' s)
    have nil := List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
    subst xs
    obtain ⟨B,E,f,n,_⟩ := ih (A:=Q) w u run z
    exact ⟨B,E,⟨fun i => ((permute h).matrix i).trans (f.mat i),f.src,f.run,f.out⟩,
      by simp only [List.length_cons] at *;omega,by simp only [List.length_cons] at *;omega⟩

theorem collect {B : Board} {D : List Gate} (f : Factor I J A B D) :
    ∃ C E, Factor I J A C E ∧ (primary C).Nodup ∧ E.length + C.length ≤ D.length + B.length ∧ primary B ⊆ primary C := by
  by_cases n : (primary B).Nodup
  · exact ⟨B,D,f,n,Nat.le_refl _,List.Subset.refl _⟩
  have multi : ∃ x, 2 ≤ (primary B).count x := by
    apply Classical.byContradiction;intro bad
    exact n (List.nodup_iff_count.mpr fun x => by apply Nat.le_of_not_gt;intro h;exact bad ⟨x,h⟩)
  obtain ⟨x,u⟩ := multi
  obtain ⟨xs,Q,h,r⟩ := divide x B
  have l := h.length_eq
  rw [List.length_append,bundle,List.length_map] at l
  have count : (primary (bundle x xs)).count x = xs.length := by
    clear h l
    induction xs with
    | nil => rfl
    | cons y ys ih =>
      change (x :: primary (bundle x ys)).count x = _
      rw [List.count_cons_self,ih];rfl
  have no : x ∉ primary Q := by
    intro m;obtain ⟨p,d,e⟩ := List.mem_map.mp m;exact r p d e
  unfold primary at u count no
  rw [(h.map Prod.fst).count_eq x,List.map_append,List.count_append,count,
    List.count_eq_zero_of_not_mem no] at u
  have z : side (bundle x xs ++ Q) ⊆ D.map val ++ J :=
    (h.map Prod.snd).symm.subset.trans f.out
  obtain ⟨y,E,m,e,o,d,_⟩ := group z f.run (by omega)
  have src : primary ((x,y)::Q) ⊆ I := by
    have p := (h.map Prod.fst).symm.subset.trans f.src
    rw [List.map_append] at p
    exact List.cons_subset.mpr ⟨(List.append_subset.mp p).1
      (List.count_pos_iff.mp (by rw [count];omega)),
      (List.append_subset.mp p).2⟩
  have q : Factor I J A ((x,y)::Q) E :=
    ⟨fun i => (f.mat i).trans (((permute h).matrix i).trans (m i)),src,e,o⟩
  have lt : ((x,y)::Q).length < B.length := by rw [List.length_cons];omega
  obtain ⟨C,H,k,b,v,o1⟩ := collect q
  refine ⟨C,H,k,b,by rw [List.length_cons] at v;omega,?_⟩
  intro a w
  apply o1
  have s := (h.map Prod.fst).subset w
  rw [List.map_append] at s
  rcases List.mem_append.mp s with s|s
  · obtain ⟨p,j,rfl⟩ := List.mem_map.mp s
    obtain ⟨v,_,rfl⟩ := List.mem_map.mp j
    exact List.mem_cons_self
  exact List.mem_cons_of_mem _ s
termination_by B.length
decreasing_by exact lt


theorem track (wf : containsAll I G) (on : primary A ⊆ G.map val ++ I) :
    ∃ B E, Factor I (side A) A B E ∧ (primary B).Nodup ∧ E.length + B.length ≤ G.length + A.length ∧
      (E.length + B.length = G.length + A.length → containsAll (primary B) G ∧
        primary A ⊆ G.map val ++ primary B) := by
  obtain ⟨B,D,f,l,h⟩ := follow (J:=side A) (D:=[]) wf on True.intro (List.Subset.refl _)
  obtain ⟨C,E,q,d,n,s⟩ := collect f
  simp only [List.length_nil,Nat.add_zero] at l h
  refine ⟨C,E,q,d,by omega,?_⟩
  intro e
  obtain ⟨v,m⟩ := h (by omega)
  have y (F : List Gate) : F.map val ++ primary B ⊆ F.map val ++ primary C :=
    fun _ u => List.mem_append.mpr ((List.mem_append.mp u).imp_right (fun m => s m))
  refine ⟨?_,m.trans (y _)⟩
  clear l h e wf on m
  induction G with
  | nil => exact True.intro
  | cons g G ih => exact ⟨y G v.1,y G v.2.1,ih v.2.2⟩
end MC.Cut.Strip.Supply
