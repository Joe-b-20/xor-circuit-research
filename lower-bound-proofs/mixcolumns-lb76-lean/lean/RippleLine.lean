import RippleZero
namespace MC.Cut.Strip.Ripple
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}
variable {c : Point}
variable {D : Mask → Prop} {W : Mask}
variable {s t₁ t₂ : Nat}
variable {l : Nat}
variable {Q : Bundle.Plan} {ρ : Mask → Mask} {E : Nat → Mask → Prop} {B : Nat → Nat}
variable {u v w : Gate} {α β : Mask → Bool}
variable {z o c₁ c₂ : Spot} {φ ψ : Nat → Mask → Bool}
variable {σ : Ink}

def Root (F : List Gate) (r : Nat) (σ : Ink) (a : Spot) :=
  ZeroAt F r σ a ∧ ∀ d, ZeroAt F r σ d → ¬Follows F r d a

def TightAt (F : List Gate) (r : Nat) (σ : Ink) :=
  loss F (atBlock r) σ ≤ (arrivals F r).length + 1

theorem Strict.one (p : Strict F r σ) (l : TightAt F r σ)
    (u : FreeAt F r σ a) (v : FreeAt F r σ d)
    (b : a ∉ arrivals F r) (c : d ∉ arrivals F r) : a = d := by
  apply Classical.byContradiction;intro n
  have nd : (a::d::arrivals F r).Nodup := List.nodup_cons.mpr
    ⟨fun t => (List.mem_cons.mp t).elim n b,List.nodup_cons.mpr ⟨c,(slotsDistinct p.ok).filter _⟩⟩
  have h : (a::d::arrivals F r).length ≤ loss F (atBlock r) σ := by
    apply subLen nd
    have z : ∀ x ∈ a::d::arrivals F r, FreeAt F r σ x := by
      intro x m;rcases List.mem_cons.mp m with rfl|m
      · exact u
      rcases List.mem_cons.mp m with rfl|m
      · exact v
      exact p.imported m
    intro x m;obtain ⟨w,t⟩ := z _ m
    exact lossMem (slot w.1 w.2.1) w.2.2 t
  rw [List.length_cons,List.length_cons] at h;unfold TightAt at l;omega

theorem Strict.exit (p : Strict F r σ) (m : ZeroAt F r σ a) :
    ∃ t, FreeAt F r σ t ∧ ¬ZeroAt F r σ t ∧ t ∉ arrivals F r := by
  let P := fun h => ∃ j, ZeroAt F r σ (j,h)
  obtain ⟨L,h,S,e,⟨j,v⟩,last⟩ := firstIn P F.reverse
    ⟨_,List.mem_reverse.mpr m.1.1,a.1,m⟩
  have w : F = S.reverse ++ h::L.reverse := by have := congrArg List.reverse e;simpa using this
  obtain ⟨t,k⟩ := p.consumer v
  have n : ¬ZeroAt F r σ t := fun l => last _ (List.mem_reverse.mp
    (laterChild p.ok w k.1.1 k.2.1)) ⟨t.1,l⟩
  exact ⟨_,p.child v k,n,fun y => n (p.pass v k y)⟩

theorem Strict.root (p : Strict F r σ) (m : ZeroAt F r σ a) : ∃ t, Root F r σ t := by
  let P := fun h => ∃ j, ZeroAt F r σ (j,h)
  obtain ⟨L,h,S,e,⟨j,v⟩,first⟩ := firstIn P F ⟨_,m.1.1,a.1,m⟩
  refine ⟨_,v,?_⟩
  intro d y k
  have z : wellFormed (h::S) := tailWF (A:=L) (by rw [←e];exact p.ok.ok.1)
  have t : val d.2 ∈ wires S := by
    have l : Child d.2 h := k.2.1
    rcases l with l|l
    · rw [l];exact (wf_cons.mp z).1.1
    rw [l];exact (wf_cons.mp z).1.2
  have r1 := (List.mem_append.mp t).resolve_right (fun z => nonstage y.1.2.1 ((stageInfo p.ok.fr).1 z))
  obtain ⟨g,b,w⟩ := List.mem_map.mp r1
  have x : g ∈ F := by rw [e];simp [b]
  have a := sameGate p.ok.fr y.1.1 x w
  rw [a] at b;exact first _ b ⟨d.1,y⟩

theorem Strict.onlyEntry (p : Strict F r σ) (l : TightAt F r σ) (m : ZeroAt F r σ a) :
    a ∈ arrivals F r := by
  obtain ⟨t,u,v,w⟩ := p.exit m
  exact Classical.byContradiction fun h => v ((p.one l m.free u h w) ▸ m)

theorem Strict.unique (p : Strict F r σ) (l : TightAt F r σ) (m : ZeroAt F r σ a)
    (n : ZeroAt F r σ d) (h : Follows F r a z) (k : Follows F r d z) : a = d := by
  apply Classical.byContradiction;intro v
  obtain ⟨a,b⟩ := p.meet m n v h k;exact b (p.onlyEntry l a)

theorem Strict.full (p : Strict F r σ) (l : TightAt F r σ) (u : Root F r σ a)
    (v : ZeroAt F r σ d ∨ ∃ z, ZeroAt F r σ z ∧ Follows F r z d)
    (ne : a ≠ d) : ∃ z, ZeroAt F r σ z ∧ ∀ k, Follows F r z k → k = d := by
  obtain ⟨t,b,n,w⟩ := p.exit u.1
  have ends {x y} (m : ZeroAt F r σ x) (h : Follows F r x y) :
      y = t ∨ ZeroAt F r σ y := by
    by_cases z : y ∈ arrivals F r
    · exact .inr (p.pass m h z)
    exact .inl (p.one l (p.child m h) b z w)
  let L := (Lens.slots F).filter fun z => decide (ZeroAt F r σ z)
  have mem (x) : x ∈ L ↔ ZeroAt F r σ x :=
    ⟨fun m => of_decide_eq_true (List.mem_filter.mp m).2,
      fun h => List.mem_filter.mpr ⟨slot h.1.1 h.1.2.1,decide_eq_true h⟩⟩
  apply Classical.byContradiction;intro h
  have take (x) : ∃ y, x ∈ L → Follows F r x y ∧ y ≠ d := by
    by_cases m : x ∈ L
    · have t : ∃ y, Follows F r x y ∧ y ≠ d := Classical.byContradiction fun e =>
        h ⟨x,(mem _).mp m,fun y z => Classical.byContradiction fun b => e ⟨_,z,b⟩⟩
      obtain ⟨y,u⟩ := t;exact ⟨y,fun _ => u⟩
    exact ⟨d,fun z => (m z).elim⟩
  let f := fun x => Classical.choose (take x)
  have k (x) (m : x ∈ L) : Follows F r x (f x) ∧ f x ≠ d :=
    Classical.choose_spec (take x) m
  have nd : (L.map f).Nodup := injMapND ((slotsDistinct p.ok).filter _)
    (fun x z y o e => p.unique l ((mem _).mp z) ((mem _).mp o)
      (k _ z).1 (by rw [e];exact (k _ o).1))
  have nad : (a::d::L.map f).Nodup := by
    refine List.nodup_cons.mpr ⟨?_,List.nodup_cons.mpr ⟨?_,nd⟩⟩
    · intro z;obtain ⟨x,y,e⟩ := List.mem_map.mp ((List.mem_cons.mp z).resolve_left ne)
      exact u.2 _ ((mem _).mp y) (e ▸ (k _ y).1)
    intro z;obtain ⟨x,y,e⟩ := List.mem_map.mp z;exact (k _ y).2 e
  have sub : a::d::L.map f ⊆ t::L := by
    refine List.cons_subset.mpr ⟨List.mem_cons_of_mem _ ((mem _).mpr u.1),List.cons_subset.mpr ⟨?_,?_⟩⟩
    · apply List.mem_cons.mpr
      rcases v with v|⟨z,m,c⟩
      · exact .inr ((mem _).mpr v)
      exact (ends m c).imp_right (mem _).mpr
    intro x z;obtain ⟨y,h,rfl⟩ := List.mem_map.mp z
    exact List.mem_cons.mpr ((ends ((mem _).mp h) (k _ h).1).imp_right (mem _).mpr)
  have := subLen nad sub
  simp only [List.length_cons,List.length_map] at this;omega

end
end MC.Cut.Strip.Ripple
