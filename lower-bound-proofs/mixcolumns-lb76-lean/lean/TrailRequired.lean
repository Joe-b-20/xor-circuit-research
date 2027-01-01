import TrailSaturate
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

variable {T : Mask} {H : List Gate}

def Repair (I : Word) (x : Mask) (g b : Gate) :=
  val b = val g ∧ b.1 ∈ I ∧ b.2 ∈ I ∧ b.1 ≠ x ∧ b.2 ≠ x

theorem essential {P : Bundle.Plan} (p : Bundle.Valid P) (l : Bundle.totalCost P ≤ 88)
    (s : i ∈ positions) (v : x ∈ Bundle.stock P i) (n : x ≠ 0) (o : x ∉ stage P.root) :
    (∃ j ∈ positions, x ∈ primary (col j)) ∨
    ∃ j ∈ positions, ∃ g ∈ P.run j, Takes x g ∧ ∀ b, ¬Repair (Bundle.supply P j) x g b := by
  by_cases a : ∃ j ∈ positions, ∃ g ∈ P.run j, Takes x g ∧ ∀ b, ¬Repair (Bundle.supply P j) x g b
  · exact .inr a
  have sel (j : Nat) (g : Gate) : ∃ b, j ∈ positions → g ∈ P.run j → Takes x g →
      Repair (Bundle.supply P j) x g b := by
    by_cases k : j ∈ positions ∧ g ∈ P.run j ∧ Takes x g
    · have w : ∃ b, Repair (Bundle.supply P j) x g b := by
        apply Classical.byContradiction;intro h
        exact a ⟨j,k.1,g,k.2.1,k.2.2,fun b t => h ⟨b,t⟩⟩
      obtain ⟨b,w⟩ := w
      exact ⟨b,fun _ _ _ => w⟩
    exact ⟨g,fun m e z => (k ⟨m,e,z⟩).elim⟩
  let f := fun j g => Classical.choose (sel j g)
  have z : RewritePlan P x f := fun j m g e t => Classical.choose_spec (sel j g) m e t
  exact .inl (indispensable p l s v n o z)

def Observer (F : List Gate) (T : Mask) (h k : Gate) :=
  (k = h ∧ ∃ j ∈ positions, val h ∈ primary (col j)) ∨
    (k ∈ F ∧ weightAt F k = 1 ∧ Child h k ∧ (∃ j ∈ usesAt F k, seeAt j T = T) ∧
      ∀ g ∈ F, 1 < weightAt F g → Child g k → g = h)

theorem xorOther (q : Exact F T r) (m : h ∈ F) (e : 1 < weightAt F h)
    (n : g ∈ F) (d : 1 < weightAt F g) : val g ^^^ T ≠ val h := by
  have y := q.contains m e
  have z := q.contains n d
  have v := q.nz
  bv_decide

theorem seeChild (p : Valid F) (u : i ∈ usesAt F k) (m : k ∈ F) (a : Child g k) :
    usedAt F i (val g) := by
  obtain ⟨y,z⟩ := p.closed _ m _ (List.mem_filter.mp u).1 (used u)
  rcases a with d|d <;> rw [d] <;> assumption

theorem separate (q : Exact F T r) (b : Prepared F T H)
    (m : h ∈ F) (e : 1 < weightAt F h) (v : k ∈ F) (u : j ∈ usesAt F k)
    (t : Takes (val h) (color seeAt j k))
    (a : ∀ g, ¬Repair (Bundle.supply (model F H) j) (val h) (color seeAt j k) g) :
    Observer F T h k := by
  obtain ⟨c,f⟩ := cleanGate q m e v u t
  have s := (List.mem_filter.mp u).1
  have single : weightAt F k = 1 := by
    have := List.length_pos_of_mem u
    by_cases d : 1 < weightAt F k
    · apply False.elim
      apply a (T,val k ^^^ T)
      refine ⟨?_,List.mem_cons_of_mem _ (List.mem_append_left _ (b.pool.cover q.base)),
        available q b v d s (used u) f,fun l => Lens.offStage e (l ▸ q.base),xorOther q m e v d⟩
      change T ^^^ (val k ^^^ T) = val (pairAt j k)
      rw [Lens.linear,fullValue q v d s (used u) f];bv_decide
    unfold weightAt at *;omega
  refine .inr ⟨v,single,c,⟨j,u,f⟩,?_⟩
  intro g n d y
  apply Classical.byContradiction;intro ne
  have diff : val g ≠ val h := fun w => ne (sameGate q.valid.fr m n w)
  have u1 := seeChild q.valid u v c
  have u2 := seeChild q.valid u v y
  have b1 := fullValue q m e s u1 f
  have b2 := fullValue q n d s u2 f
  apply a (val h ^^^ T,val g ^^^ T)
  refine ⟨?_,available q b m e s u1 f,available q b n d s u2 f,
    xorOther q m e m e,xorOther q m e n d⟩
  change (val h ^^^ T) ^^^ (val g ^^^ T) = seeAt j k.1 ^^^ seeAt j k.2
  rcases c with l|l <;> rcases y with w|w <;> rw [l] at b1 ⊢ <;> rw [w] at b2 ⊢ <;> bv_decide

theorem observer (q : Exact F T r) (m : h ∈ F) (e : 1 < weightAt F h) :
    ∃ k, Observer F T h k := by
  obtain ⟨i,j,v⟩ := orient q m e
  obtain ⟨H,b⟩ := prepare q.valid T
  have u := v.2.2.2.1
  have s := (List.mem_filter.mp u).1
  have l := modelStock q.valid b.pool s m u
  rw [v.2.2.2.2.2.2] at l
  have f : Bundle.Valid (model F H) := Flow.baseOK q.valid b.pool.wf b.pool.fr (promoted q.valid b.pool)
  rcases essential f (modelCost q b.pool) s l (Flow.nonzero q.valid u)
      (notPure q v b.pool.fr) with w|⟨k,z,g,y,t,a⟩
  · exact ⟨h,.inl ⟨rfl,w⟩⟩
  obtain ⟨o,yy,rfl⟩ := List.mem_map.mp y
  obtain ⟨c,d⟩ := List.mem_filter.mp yy
  exact ⟨o,separate q b m e c (List.mem_filter.mpr ⟨z,(Bool.and_eq_true_iff.mp d).1⟩) t a⟩
#print axioms observer

end
end MC.Cut.Strip.Trail
