import Charge94
namespace MC.Cut.Strip.Fold.Triad
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h k : Gate} {X Y Z : Mask} {ρ : Mask → Mask}

/-- A charged reader. The continuation is needed only at a reader of two
different foreign masks. -/
def NextReader (F : List Gate) (X : Mask) (g : Gate) :=
  g ∈ F ∧ val g ∉ stage F ∧ readsMask g X ∧
    (∀ Y, Foreign F Y → Y ≠ X → readsMask g Y → ∃ k ∈ F, val k ∉ stage F ∧ Child g k)

def TwoReaders (F : List Gate) (X : Mask) :=
  ∃ g h, g ≠ h ∧ NextReader F X g ∧ NextReader F X h

namespace ReaderCount

def Twice (F : List Gate) (X Y Z : Mask) (g : Gate) :=
  (NextReader F X g ∧ NextReader F Y g) ∨
  (NextReader F X g ∧ NextReader F Z g) ∨
  (NextReader F Y g ∧ NextReader F Z g)

def Uncounted (F : List Gate) (X Y Z : Mask) (ρ : Mask → Mask) (g : Gate) :=
  freeMap F ρ g ∧ ¬NextReader F X g ∧ ¬NextReader F Y g ∧ ¬NextReader F Z g

def Pairs (X Y Z A : Mask) := A = X ^^^ Y ∨ A = X ^^^ Z ∨ A = Y ^^^ Z

theorem two (u : TwoReaders F X) :
    2 ≤ (F.filter fun g => decide (NextReader F X g)).length := by
  obtain ⟨g,h,e,m,n⟩ := u
  apply subLen (show [g,h].Nodup by simp [e])
  exact List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨m.1,decide_eq_true m⟩,
    List.cons_subset.mpr ⟨List.mem_filter.mpr ⟨n.1,decide_eq_true n⟩,List.nil_subset _⟩⟩

theorem charge (a : ρ X = 0) (u : NextReader F X g) : freeMap F ρ g := by
  apply decide_eq_true
  refine ⟨u.2.1,?_⟩
  rcases u.2.2.1 with e|e
  · exact .inl (e ▸ a)
  exact .inr (.inl (e ▸ a))

theorem count (ind : RankEdit.Pair.three F X Y Z) (a : ρ X = 0) (b : ρ Y = 0)
    (c : ρ Z = 0) (L : List Gate) :
    (L.filter fun g => decide (NextReader F X g)).length +
      (L.filter fun g => decide (NextReader F Y g)).length +
      (L.filter fun g => decide (NextReader F Z g)).length +
      (L.filter fun g => decide (Uncounted F X Y Z ρ g)).length ≤
    (L.filter (freeMap F ρ)).length + (L.filter fun g => decide (Twice F X Y Z g)).length := by
  induction L with
  | nil => simp
  | cons g L ih =>
    have impossible (x : NextReader F X g) (y : NextReader F Y g) (z : NextReader F Z g) :
        False := by
      have d := ind.2.2.2
      have s := x.2.2.1;have t := y.2.2.1;have u := z.2.2.1
      unfold Portals.plane at d;unfold readsMask at s t u;bv_decide
    by_cases x : NextReader F X g <;> by_cases y : NextReader F Y g <;>
        by_cases z : NextReader F Z g
    · exact (impossible x y z).elim
    all_goals
      first | have q := charge a x | have q := charge b y | have q := charge c z |
        cases q : freeMap F ρ g
    all_goals
      simp only [List.filter_cons,Twice,Uncounted,q,x,y,z,decide_true,decide_false,
        Bool.false_eq_true,↓reduceIte,List.length_cons,and_false,and_true,
        or_false,or_true,not_true_eq_false,not_false_eq_true] at ih ⊢
      omega

theorem pairVal (x : NextReader F X g) (y : NextReader F Y g) (d : X ≠ Y) :
    val g = X ^^^ Y := by
  have u := x.2.2.1;have v := y.2.2.1
  unfold readsMask at u v;unfold val;bv_decide

theorem info (ind : RankEdit.Pair.three F X Y Z) (m : Twice F X Y Z g) :
    g ∈ F ∧ val g ∉ stage F ∧ Pairs X Y Z (val g) ∧
      ∃ k ∈ F, val k ∉ stage F ∧ Child g k := by
  obtain ⟨_,fy,fz,xy,z⟩ := ind
  unfold Portals.plane at z
  rcases m with ⟨x,y⟩|⟨x,w⟩|⟨y,w⟩
  · exact ⟨x.1,x.2.1,.inl (pairVal x y xy),x.2.2.2 _ fy (Ne.symm xy) y.2.2.1⟩
  · exact ⟨x.1,x.2.1,.inr (.inl (pairVal x w (by bv_decide))),x.2.2.2 _ fz (by bv_decide) w.2.2.1⟩
  exact ⟨y.1,y.2.1,.inr (.inr (pairVal y w (by bv_decide))),y.2.2.2 _ fz (by bv_decide) w.2.2.1⟩


theorem classify (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (l : Lin ρ) (a : ρ X = 0) (b : ρ Y = 0) (c : ρ Z = 0)
    (m : Twice F X Y Z g) (n : val k ∉ stage F) (d : Child g k) :
    Uncounted F X Y Z ρ k ∨ val k = X ^^^ Y ^^^ Z := by
  have y := info ind m
  have z := y.2.2.1
  have zero : ρ (val g) = 0 := by
    rcases z with e|e|e <;> rw [e,l.linear] <;> simp [a,b,c]
  have free : freeMap F ρ k := by
    apply decide_eq_true;refine ⟨n,?_⟩
    rcases d with e|e
    · exact .inl (e ▸ zero)
    exact .inr (.inl (e ▸ zero))
  by_cases e : val k = X ^^^ Y ^^^ Z
  · exact .inr e
  have sx := RankEdit.Pair.present p ind.1
  have sy := RankEdit.Pair.present p ind.2.1
  have sz := RankEdit.Pair.present p ind.2.2.1
  have gx : val g ≠ X := fun t => y.2.1 (t.symm ▸ sx)
  have gy : val g ≠ Y := fun t => y.2.1 (t.symm ▸ sy)
  have gz : val g ≠ Z := fun t => y.2.1 (t.symm ▸ sz)
  have kx : val k ≠ X := fun t => n (t.symm ▸ sx)
  have ky : val k ≠ Y := fun t => n (t.symm ▸ sy)
  have kz : val k ≠ Z := fun t => n (t.symm ▸ sz)
  have h : ¬readsMask k X ∧ ¬readsMask k Y ∧ ¬readsMask k Z := by
    unfold Child at d;unfold Pairs at z
    unfold val at kx ky kz e;unfold readsMask;bv_decide
  exact .inl ⟨free,fun w => h.1 w.2.2.1,fun w => h.2.1 w.2.2.1,fun w => h.2.2 w.2.2.1⟩

/-- If two different pair sums select the same child, its value is the third
pair sum. It cannot itself be a double reader, and no other double reader
can have this value in a fresh circuit. -/
theorem sharedChild (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (m : Twice F X Y Z g) (n : Twice F X Y Z h) (ne : g ≠ h)
    (a : Child g k) (b : Child h k) :
    val k ≠ X ^^^ Y ^^^ Z ∧
    (∀ t, Twice F X Y Z t → t = g ∨ t = h ∨ val t = val k) := by
  obtain ⟨mg,_,e,_⟩ := info ind m
  obtain ⟨mh,_,f,_⟩ := info ind n
  have diff : val g ≠ val h := fun eq => ne (sameGate p.fr mh mg eq)
  have eq : val k = val g ^^^ val h := by
    unfold Child at a b;change k.1 ^^^ k.2 = val g ^^^ val h;bv_decide
  have nx := ind.1.1;have ny := ind.2.1.1;have nz := ind.2.2.1.1
  unfold Pairs at e f
  refine ⟨by bv_decide,?_⟩
  intro t v
  obtain ⟨mt,_,w,_⟩ := info ind v
  unfold Pairs at w
  have u : val t = val g ∨ val t = val h ∨ val t = val k := by bv_decide
  exact u.imp (sameGate p.fr mg mt) (fun r => r.imp_left (sameGate p.fr mh mt))

theorem credit (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (l : Lin ρ) (a : ρ X = 0) (b : ρ Y = 0) (c : ρ Z = 0) :
    (F.filter fun g => decide (Twice F X Y Z g)).length ≤
      (F.filter fun g => decide (Uncounted F X Y Z ρ g)).length + 1 := by
  let D := F.filter fun g => decide (Twice F X Y Z g)
  let E := F.filter fun g => decide (Uncounted F X Y Z ρ g)
  have twice (g) (m : g ∈ D) : Twice F X Y Z g := of_decide_eq_true (List.mem_filter.mp m).2
  have nd : D.Nodup := (gatesND p.fr).filter _
  have sel (g) : ∃ k, g ∈ D → k ∈ F ∧ val k ∉ stage F ∧ Child g k := by
    by_cases m : g ∈ D
    · obtain ⟨k,u,n,e⟩ := (info ind (twice _ m)).2.2.2
      exact ⟨k,fun _ => ⟨u,n,e⟩⟩
    exact ⟨g,fun u => (m u).elim⟩
  let f := fun g => Classical.choose (sel g)
  have nxt (g) (m : g ∈ D) : f g ∈ F ∧ val (f g) ∉ stage F ∧ Child g (f g) :=
    Classical.choose_spec (sel g) m
  have eitherC (g) (m : g ∈ D) :
      Uncounted F X Y Z ρ (f g) ∨ val (f g) = X ^^^ Y ^^^ Z :=
    classify p ind l a b c (twice _ m) (nxt _ m).2.1 (nxt _ m).2.2
  by_cases inj : ∀ g ∈ D, ∀ h ∈ D, val (f g) = val (f h) → g = h
  · have u := injMapND (f:=fun g => val (f g)) nd inj
    have sub : D.map (fun g => val (f g)) ⊆ (X ^^^ Y ^^^ Z)::E.map val := by
      intro x m
      obtain ⟨g,q,rfl⟩ := List.mem_map.mp m
      rcases eitherC _ q with n|n
      · have k : f g ∈ E := List.mem_filter.mpr ⟨(nxt _ q).1,decide_eq_true n⟩
        exact List.mem_cons_of_mem _ (List.mem_map_of_mem k)
      exact List.mem_cons.mpr (.inl n)
    have v := subLen u sub
    rw [List.length_map,List.length_cons,List.length_map] at v
    exact v
  obtain ⟨g,m,h,n,ne,y⟩ : ∃ g ∈ D, ∃ h ∈ D, g ≠ h ∧ f g = f h := by
    apply Classical.byContradiction;intro bad
    exact inj (fun _ m _ n eq => Classical.byContradiction
      (fun ne => bad ⟨_,m,_,n,ne,sameGate p.fr (nxt _ n).1 (nxt _ m).1 eq⟩))
  have q : Child h (f g) := y.symm ▸ (nxt _ n).2.2
  obtain ⟨v,w⟩ := sharedChild p ind (twice _ m) (twice _ n) ne (nxt _ m).2.2 q
  have use := (eitherC _ m).resolve_right v
  have u : f g ∈ E := List.mem_filter.mpr ⟨(nxt _ m).1,decide_eq_true use⟩
  have sub : D ⊆ [g,h] := by
    intro t r
    rcases w _ (twice _ r) with rfl|rfl|e
    · simp
    · simp
    have eq := sameGate p.fr (nxt _ m).1 (List.mem_filter.mp r).1 e
    have t1 : Twice F X Y Z (f g) := eq ▸ twice _ r
    rcases t1 with ⟨x,_⟩|⟨x,_⟩|⟨x,_⟩
    · exact (use.2.1 x).elim
    · exact (use.2.1 x).elim
    exact (use.2.2.1 x).elim
  have z : D.length ≤ 2 := subLen nd sub
  have t := List.length_pos_of_mem u
  change D.length ≤ E.length + 1
  omega

end ReaderCount

/-- Three masks with two distinct readers each provide five free gates.
A repeated gate gets credit through a child, with at most one loss. -/
theorem saveFive (p : Valid F) (ind : RankEdit.Pair.three F X Y Z)
    (x : TwoReaders F X) (y : TwoReaders F Y) (z : TwoReaders F Z)
    (l : Lin ρ) (a : ρ X = 0) (b : ρ Y = 0) (c : ρ Z = 0) :
    5 ≤ (F.filter (freeMap F ρ)).length := by
  have u := ReaderCount.count ind a b c F
  have v := ReaderCount.credit p ind l a b c
  have q := ReaderCount.two x;have t := ReaderCount.two y;have s := ReaderCount.two z
  omega

end
end MC.Cut.Strip.Fold.Triad
