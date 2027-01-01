import ZoneImage
namespace MC.Cut.Strip.Zones
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Innovations (sums)
open Joint
set_option maxHeartbeats 3500000
set_option maxRecDepth 7800
variable {F G : List Gate} {g : Gate} {x : Mask} {i j : Nat}
theorem localDiagonal (p : Local F) (u : residue 4 x = 0) (m : x ∈ box (stage F) 4 F) (n : x ≠ 0) :
    image x ∈ both ∧ high (image x) = high x ∧ x ∈ wires F ∧ insideZone 3 x ∧ image x ≠ 0 ∨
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
  apply beq_iff_eq.mpr
  generalize val g = y at b u ⊢
  rw [show footprint 3 = 0x8c8c8c8c by decide]
  simp only [residue,diagWord,prev,stripe] at b u
  bv_decide

theorem needFour (p : Local F)
    (s : delta F 4 = 0) {A : List Gate}
    (run : ∀ x ∈ wires F, insideZone 3 x → image x ≠ 0 → image x ∈ wires A) :
    spans (diagIn (wires A)) := by
  let J := box (stage F) 4 F
  obtain ⟨Q,w,o,k⟩ := groupRun p (j:=4) (by decide)
  have permit : Permits (0::stage F) (0::J) 4 := by
    have y := (boxInfo (stage F) 4 F).2.1
    rw [if_pos (by decide)] at y
    intro x m
    rcases List.mem_cons.mp m with rfl|t
    · exact .inl List.mem_cons_self
    exact (y _ t).imp_left fun b => List.mem_cons_of_mem _ b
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
    rcases localDiagonal p d ((List.mem_cons.mp (f.src m)).resolve_left l) l with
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

theorem elevenThird (p : Local F)
    (s : delta F 4 = 0) : 11 ≤ (F.filter (active3)).length := by
  obtain ⟨A,w,r,u,b⟩ := replay3 p (List.Subset.refl _) p.ok.1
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
  have a := counted w r v (List.Subset.refl _) l q
  have t : A.filter (region (wires A)) = A.filter (fun g => low (val g) != 0) := by
    apply List.filter_congr
    intro g m
    have d : val g ∈ wires A := tailVal (List.mem_map_of_mem m)
    simp [region,d]
  rw [area,t] at a;omega

end MC.Cut.Strip.Zones
