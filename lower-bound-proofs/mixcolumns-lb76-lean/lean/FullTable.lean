import NoDirect
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Spill
open MC.Innovations (sums)
variable {M : Mask} {a b : Gate}

private theorem countBy {α : Type} [DecidableEq α] (T : List α) (R : Gate → α → Prop)
    (nd : G.Nodup) (all : ∀ g ∈ G, ∃ a ∈ T, R g a)
    (one : ∀ g ∈ G, ∀ h ∈ G, ∀ a ∈ T, R g a → R h a → g = h) :
    G.length ≤ T.length := by
  induction G generalizing T with
  | nil => simp
  | cons g G ih =>
    obtain ⟨a,x,d⟩ := all _ List.mem_cons_self
    have rem : T.erase a ⊆ T := List.erase_subset
    obtain ⟨n,m⟩ := List.nodup_cons.mp nd
    have q : G.length ≤ (T.erase a).length := by
      apply ih _ m
      · intro h u
        obtain ⟨b,y,j⟩ := all _ (List.mem_cons_of_mem _ u)
        have ne : b ≠ a := by
          intro e
          subst b
          exact n ((one _ (List.mem_cons_of_mem _ u) _ List.mem_cons_self a x j d) ▸ u)
        exact ⟨b,(List.mem_erase_of_ne ne).mpr y,j⟩
      intro i l j y b k
      exact one _ (List.mem_cons_of_mem _ l) _ (List.mem_cons_of_mem _ y) b (rem k)
    rw [List.length_erase_of_mem x] at q
    have := List.length_pos_of_mem x
    rw [List.length_cons];omega

structure FullTable (F : List Gate) (B : Nat → Bool) (M : Mask) (L : List Gate) : Prop where
  lone : ∀ a ∈ surplus F B M L, ∃ g, Pays F B M g ∧ LoneLabel F B M L g a
  pair : ∀ a ∈ surplus F B M L, ∀ b ∈ surplus F B M L, a ≠ b →
    ∃ g, Pays F B M g ∧ val a ∈ eqn g ∧ val b ∈ eqn g ∧
      ∀ j ∈ carriers F B M, val j ∈ eqn g → j ∈ L ∨ j = a ∨ j = b

theorem fullTable (p : Valid F) (w : Window B M)
    (basis : (sums (L.map (ext M))).Nodup)
    (full : (tickets (surplus F B M L)).length ≤ (altered F B M).length) :
    FullTable F B M L := by
  let G := altered F B M
  have nd : G.Nodup := ((gatesND p.fr).filter _).filter _
  have q (g) (m : g ∈ G) : Pays F B M g := by
    obtain ⟨v,s,t,u⟩ := members m
    exact ⟨v,s,t,u⟩
  let D := surplus F B M L
  have sub (j) (m : j ∈ D) : j ∈ F := (mx (List.mem_filter.mp m).1).1
  have all (g) (m : g ∈ G) : ∃ t ∈ tickets D, paidBy F B M L g t := by
    obtain ⟨a,t,v⟩ := (q _ m).hasSurplus p w basis
    by_cases u : LoneLabel F B M L g a
    · exact ⟨.inl a,List.mem_append.mpr (.inl (List.mem_map_of_mem t)),u⟩
    have more : ∃ b ∈ D, val b ∈ eqn g ∧ b ≠ a := by
      apply Classical.byContradiction;intro bad
      apply u
      refine ⟨v,?_⟩
      intro j i k
      by_cases z : j ∈ L
      · exact .inl z
      exact .inr (Classical.byContradiction fun e =>
        bad ⟨j,List.mem_filter.mpr ⟨i,decide_eq_true z⟩,k,e⟩)
    obtain ⟨b,e,h,f⟩ := more
    rcases memberEdge e t f with j|j
    · exact ⟨.inr (b,a),List.mem_append.mpr (.inr (List.mem_map_of_mem j)),decide_eq_true ⟨f,h,v⟩⟩
    exact ⟨.inr (a,b),List.mem_append.mpr (.inr (List.mem_map_of_mem j)),decide_eq_true ⟨Ne.symm f,v,h⟩⟩
  have one (g) (m : g ∈ G) (h) (k : h ∈ G) (t) (s : t ∈ tickets D)
      (x : paidBy F B M L g t) (y : paidBy F B M L h t) : g = h := by
    cases t with
    | inl a => exact loneUnique p w basis (q g m) (q h k) x y
    | inr e =>
      have i : e ∈ edges D := by simpa [tickets] using s
      obtain ⟨l,r⟩ := edgeIn i
      exact pairUnique p (q _ m).mem (q _ k).mem (sub _ l) (sub _ r) x y
  have cover (t) (i : t ∈ tickets D) :
      ∃ g ∈ G, paidBy F B M L g t ∧ ∀ u ∈ tickets D, paidBy F B M L g u → u = t := by
    apply Classical.byContradiction
    intro bad
    let S := (tickets D).filter (fun j => decide (j ≠ t))
    have k : S.length < (tickets D).length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨t,i,by simp⟩
    apply Nat.not_lt_of_ge full
    apply Nat.lt_of_le_of_lt _ k
    apply countBy S (paidBy F B M L) nd
    · intro g m
      obtain ⟨u,s,e⟩ := all g m
      by_cases n : u = t
      · subst u
        apply Classical.byContradiction;intro no
        apply bad
        refine ⟨g,m,e,?_⟩
        intro u h r
        exact Classical.byContradiction fun z => no ⟨u,List.mem_filter.mpr ⟨h,by simp [z]⟩,r⟩
      exact ⟨u,List.mem_filter.mpr ⟨s,by simp [n]⟩,e⟩
    exact fun g m h l u s => one g m h l u (List.mem_filter.mp s).1
  constructor
  · intro a i
    obtain ⟨g,m,e,_⟩ := cover (.inl a) (List.mem_append.mpr (.inl (List.mem_map_of_mem i)))
    exact ⟨g,q g m,e⟩
  intro a i b j n
  obtain ⟨e,s,v⟩ : ∃ e ∈ edges D, e = (a,b) ∨ e = (b,a) := by
    rcases memberEdge i j n with h|h
    · exact ⟨_,h,.inl rfl⟩
    exact ⟨_,h,.inr rfl⟩
  obtain ⟨g,m,f,k⟩ := cover (.inr e) (List.mem_append.mpr (.inr (List.mem_map_of_mem s)))
  have f' : uses g e := f
  have o : val a ∈ eqn g ∧ val b ∈ eqn g := by
    have xy := (of_decide_eq_true f').2
    rcases v with rfl|rfl
    · exact xy
    exact xy.symm
  refine ⟨g,q g m,o.1,o.2,?_⟩
  intro z h l
  by_cases r : z ∈ L
  · exact .inl r
  by_cases u : z = a
  · exact .inr (.inl u)
  have zD : z ∈ D := List.mem_filter.mpr ⟨h,decide_eq_true r⟩
  obtain ⟨d,y,t⟩ := incident i zD (Ne.symm u) o.1 l
  obtain ⟨y,t'⟩ := List.mem_filter.mp y
  have ed : d = e := Sum.inr.inj (k (.inr d) (List.mem_append.mpr (.inr (List.mem_map_of_mem y))) t')
  rcases t with t|t <;> rcases v with v|v <;> rw [t,v] at ed <;> simp at ed <;> grind

end Spill
end
end MC.Cut.Strip.Fold.Triad.Core
