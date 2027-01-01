import RouteImage
namespace MC.Cut.Strip.Routes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 4400000
set_option maxRecDepth 11000
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
noncomputable section
open Classical
theorem localDiagonal (p : Valid F) (u : residue 4 x = 0) (y : usedAt F 4 x) (m : x ∈ box (stage F) 4 F) (n : x ≠ 0) :
    image x ∈ both ∧ high (image x) = high x ∧ x ∈ wires F ∧ usedAt F 3 x ∧ image x ≠ 0 ∨
    high x = 0 := by
  have zero (e : x ∈ stage F) : high x = 0 := by
    by_cases a : nib 7 x = 0
    · simpa [high] using extract 7 (by decide) x 0 (a.trans (nib0 7).symm)
    have h := highOnly 4 x ((stageInfo p.fr).2.2.1 _ e 7 (by decide) a) (.inr rfl)
    exact (n (h.symm.trans u)).elim
  obtain ⟨_,d,o⟩ := boxInfo (stage F) 4 F
  rw [if_pos (by decide)] at d
  rcases d x m with b|b
  · exact .inr (zero b)
  rw [(freeAt (j:=4) (.inr rfl)).2.1] at b
  obtain ⟨a,b1,b2,l,q,_⟩ := fourth x u b n
  by_cases r : x ∈ stage F
  · exact .inr (zero r)
  obtain ⟨g,v,rfl,_⟩ := (o x m).resolve_left r
  refine .inl ⟨a,b2,tailVal (List.mem_map_of_mem v),?_,b1⟩
  exact borrowed (i:=3) (.inr rfl) m y

theorem needFour (p : Valid F)
    (s : delta F 4 = 0) {A : List Gate}
    (run : ∀ x ∈ wires F, usedAt F 3 x → image x ≠ 0 → image x ∈ wires A) :
    spans (diagIn (wires A)) := by
  let J := (box (stage F) 4 F).filter (usedAt F 4)
  obtain ⟨Q,w,o,k⟩ := insideRun p (j:=4) (by decide)
  have permit : Permits (0::stage F) (0::J) 4 := by
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inl List.mem_cons_self
    exact (y _ (List.mem_filter.mp t).1).imp_left fun b => List.mem_cons_of_mem _ b
  obtain ⟨C,E,f,_,t⟩ := factor w o
  obtain ⟨W,b,h⟩ := Joint.eliminate (j:=4) (.inr rfl) (Back.purePlus p.fr) permit f
  rw [show (col 4).length = 4 by rfl] at t
  have y : feeAt (stage F) 4 = L Kind.first (book 4 (stage F)) := by
    rw [feeAt,if_pos (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero]
  rw [delta,y,show billAt 4 = 14 by decide] at s
  rw [Back.bookUnit] at h

  have e : W = [] := List.eq_nil_of_length_eq_zero (by omega)
  have u := rowSpan (j:=4) (.inr rfl) f.mat (stripe 7) ((diagIn (wires A)).map high) (by
    intro x m
    have d : residue 4 x = 0 := by simpa [e,Innovations.sums] using b x m
    by_cases l : x = 0
    · simp [l];exact Innovations.zero _
    obtain ⟨h1,h2⟩ := List.mem_filter.mp ((List.mem_cons.mp (f.src m)).resolve_left l)
    rcases localDiagonal p d h2 h1 l with
      ⟨o1,o2,o3,o4,o5⟩|o1
    · exact memberSum (List.mem_map.mpr ⟨image x,List.mem_filter.mpr ⟨o1,
        List.contains_iff_mem.mpr (run _ o3 o4 o5)⟩,o2⟩)
    rw [show x &&& stripe 7 = 0 from o1];exact Innovations.zero _)
  have eq : (primary (col 1)).map high = (primary (col 4)).map high := by native_decide
  apply List.all_eq_true.mpr
  intro x d
  have y1 : high x ∈ (primary (col 4)).map high := eq ▸ List.mem_map_of_mem d
  obtain ⟨a1,a2,a3⟩ := List.mem_map.mp y1
  exact List.contains_iff_mem.mpr (a3 ▸ (show high a1 ∈ _ from u _ a2))

theorem twelveThird (p : Valid F)
    (s : delta F 4 = 0) : 12 ≤ (F.filter ((active3 F))).length := by
  obtain ⟨A,w,_,u,b⟩ := replay3 p (List.Subset.refl _) p.ok.1
  have q := needFour p s u
  have l : goals ⊆ wires A := by
    have f : goals = (primary (col 3)).map image ∧
        (primary (col 3)).all (fun x => image x != 0) := by native_decide
    rw [f.1]
    intro x m
    obtain ⟨y,d,rfl⟩ := List.mem_map.mp m
    obtain ⟨k,h⟩ := output3 p d
    exact u _ k h (bne_iff_ne.mp (List.all_eq_true.mp f.2 _ d))
  have v : Sealed (wires A) A := fun g m _ =>
    ⟨allWires w m (by simp [eqn]),allWires w m (by simp [eqn])⟩
  have a := Twelve.twelve w v (List.Subset.refl _) l q
  have t : A.filter (region (wires A)) = A.filter (fun g => low (val g) != 0) := by
    apply List.filter_congr
    intro g m
    have d : val g ∈ wires A := tailVal (List.mem_map_of_mem m)
    simp [region,d]
  rw [area,t] at a;omega


open Twelve
theorem rightThird (p : Valid F) (small : delta F 4 ≤ 1)
    (near : book 4 (stage F) ∈ Back.nearSet) :
    11 ≤ (F.filter (active3 F)).length := by
  obtain ⟨A,w,_,u,b⟩ := replay3 p (List.Subset.refl _) p.ok.1
  have sealA : Sealed (wires A) A := fun g m _ =>
    ⟨allWires w m (by simp [eqn]),allWires w m (by simp [eqn])⟩
  obtain ⟨L,k,n,h⟩ := compress w sealA
  have t : A.filter (region (wires A)) = A.filter (fun g => low (val g) != 0) := by
    apply List.filter_congr
    intro g m
    have d : val g ∈ wires A := tailVal (List.mem_map_of_mem m)
    simp [region,d]
  rw [area,t] at n
  let f : Mask → V := fun x => Twelve.pack (image x)
  have ext (x : Mask) (m : x ∈ wires F) (e : usedAt F 3 x) : Known L (f x) := by
    by_cases z : image x = 0
    · unfold f;rw [z];exact .inl (by decide)
    exact h _ (u _ m e z) (u _ m e z)
  have o : Right.got L := by
    intro v m
    have y : Twelve.fixed = (primary (col 3)).map (fun x => Twelve.pack (image x)) := by native_decide
    rw [y] at m
    obtain ⟨x,l,rfl⟩ := List.mem_map.mp m
    exact ext _ (output3 p l).1 (output3 p l).2
  obtain ⟨Q,d,r,l⟩ := insideRun p (j:=4) (by decide)
  have v := Right.firstCap (stage F) 4 (.inr rfl) (size F 4) small
  have lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y := by
    intro x y;unfold f;rw [imageXor,linearPack]
  apply Nat.le_trans (Right.forceEleven (j:=4) (I:=stage F) (.inr rfl) k o lin
    (by decide) (by unfold Right.targets f;native_decide) _ _ near d r (by omega)) (by omega)
  · intro x m nz
    rcases List.mem_cons.mp m with rfl|s
    · exact (nz (nib0 4)).elim
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    rcases y _ (List.mem_filter.mp s).1 with a|a
    · have pure := (stageInfo p.fr).2.2.1 _ a 4 (by decide) nz
      refine ⟨pure,a,?_⟩
      unfold localTo stripe at pure
      unfold f image Twelve.pack stripe V;bv_decide
    rw [(freeAt (j:=4) (.inr rfl)).2.1] at a
    exact (nz (vanish (by decide) a)).elim
  intro x m zero
  rcases List.mem_cons.mp m with rfl|s
  · exact .inl (by decide)
  obtain ⟨a,c⟩ := List.mem_filter.mp s
  apply ext
  · rcases (boxInfo (stage F) 4 F).2.2 _ a with y|⟨g,q,rfl,_⟩
    · exact (stageInfo p.fr).2.1 y
    exact tailVal (List.mem_map_of_mem q)
  exact borrowed (i:=3) (.inr rfl) a c

end
end MC.Cut.Strip.Routes
