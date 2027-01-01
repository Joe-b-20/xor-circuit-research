import PortControl
namespace MC.Cut
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
set_option maxHeartbeats 1800000
set_option maxRecDepth 6400
variable {I J : Word} {G D : List Gate} {A B : Board}

structure Factor (I J : Word) (A B : Board) (D : List Gate) : Prop where
  mat : ∀ i, pull A i = pull B i
  src : primary B ⊆ I
  run : containsAll J D
  out : side B ⊆ D.map val ++ J

theorem group {v : Mask} {xs : Word} {R : Board} (on : side (bundle v xs ++ R) ⊆ D.map val ++ J)
    (wf : containsAll J D) (pos : 0 < xs.length) :
    ∃ y E, (∀ i, pull (bundle v xs ++ R) i = pull ((v,y)::R) i) ∧
      containsAll J E ∧ side ((v,y)::R) ⊆ E.map val ++ J ∧
      E.length + 1 = D.length + xs.length ∧ D.map val ++ J ⊆ E.map val ++ J := by
  induction xs generalizing D with
  | nil => simp at pos
  | cons a xs ih =>
    cases xs with
    | nil => exact ⟨a,D,fun _ => rfl,wf,on,rfl,List.Subset.refl _⟩
    | cons b xs =>
      change a :: b :: side (bundle v xs ++ R) ⊆ _ at on
      obtain ⟨p,q,r⟩ := (show a ∈ D.map val ++ J ∧ b ∈ D.map val ++ J ∧
          side (bundle v xs ++ R) ⊆ D.map val ++ J by simpa only [List.cons_subset] using on)
      have sub : side (bundle v (b::xs) ++ R) ⊆ D.map val ++ J := List.cons_subset.mpr ⟨q,r⟩
      -- Keep the first tag as a pending contribution while combining the rest.
      obtain ⟨y,E,m,w,o,l,d⟩ := ih (D:=D) sub wf (by simp)
      obtain ⟨h,t⟩ := List.cons_subset.mp o
      refine ⟨a ^^^ y,(a,y)::E,?_,⟨d p,h,w⟩,List.cons_subset.mpr
        ⟨List.mem_cons_self,fun _ f => List.mem_cons_of_mem _ (t f)⟩,by simp at l ⊢;omega,
        fun _ f => List.mem_cons_of_mem _ (d f)⟩
      intro i
      change pull ((v,a)::(bundle v (b::xs) ++ R)) i = _
      rw [show pull ((v,a)::(bundle v (b::xs) ++ R)) i = pull ((v,a)::(v,y)::R) i by
        change (if v.getLsbD i then a else 0) ^^^ pull _ i = _;rw [m];rfl]
      exact (merge v a y R).matrix i

theorem cross (wf : containsAll I G) (on : primary A ⊆ G.map val ++ I)
    (run : containsAll J D) (out : side A ⊆ D.map val ++ J) :
    ∃ B E, Factor I J A B E ∧ E.length + B.length ≤ G.length + D.length + A.length := by
  induction G generalizing A D with
  | nil => exact ⟨A,D,⟨fun _ => rfl,on,run,out⟩,by simp⟩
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
      obtain ⟨B,H,f,n⟩ := ih (A:=(g.1,y)::(g.2,y)::Q) (D:=E) w
        (List.cons_subset.mpr ⟨a,List.cons_subset.mpr ⟨b,u⟩⟩) e
        (List.cons_subset.mpr ⟨(List.cons_subset.mp o).1,o⟩)
      refine ⟨B,H,⟨fun i => ((permute h).matrix i).trans ((m i).trans
        (((separate g.1 g.2 y Q).matrix i).trans (f.mat i))),f.src,f.run,f.out⟩,?_⟩
      simp only [List.length_cons] at n ⊢;omega
    have nil := List.eq_nil_of_length_eq_zero (show xs.length = 0 by omega)
    subst xs
    obtain ⟨B,E,f,n⟩ := ih (A:=Q) w u run z
    exact ⟨B,E,⟨fun i => ((permute h).matrix i).trans (f.mat i),f.src,f.run,f.out⟩,
      by simp only [List.length_cons] at *;omega⟩

theorem unique {B : Board} {D : List Gate} (f : Factor I J A B D) :
    ∃ C E, Factor I J A C E ∧ (primary C).Nodup ∧ E.length + C.length ≤ D.length + B.length := by
  by_cases n : (primary B).Nodup
  · exact ⟨B,D,f,n,Nat.le_refl _⟩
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
  obtain ⟨C,H,k,b,v⟩ := unique q
  exact ⟨C,H,k,b,by rw [List.length_cons] at v;omega⟩
termination_by B.length
decreasing_by exact lt

theorem factor (wf : containsAll I G) (on : primary A ⊆ G.map val ++ I) :
    ∃ B E, Factor I (side A) A B E ∧ (primary B).Nodup ∧ E.length + B.length ≤ G.length + A.length := by
  obtain ⟨B,D,f,l⟩ := cross (J:=side A) (D:=[]) wf on True.intro (List.Subset.refl _)
  obtain ⟨C,E,q,d,n⟩ := unique f
  exact ⟨C,E,q,d,by simp at l;omega⟩
#print axioms MC.Cut.factor
end MC.Cut
