import PieceFrontier

namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual
set_option maxHeartbeats 3600000
set_option maxRecDepth 6000
variable {F T : List Gate} {t : Bool} {U : Word} {h k x : Mask} {g : Gate}

/-- A boundary occurrence accompanied by the unique even label of an arm. -/
def Pays (t : Bool) (x h : Mask) (g : Gate) : Prop :=
  x ∈ eqn g ∧ ∃ d ∈ eqn g, oddMask d = false ∧ h ^^^ d ∈ core t ∧
    ∀ y ∈ eqn g, oddMask y = false → y = d

theorem paid (p : Duality t F T U) (m : Rich t F h)
    (q : x ∈ (bucket t h).flatten) : ∃ g ∈ F, Pays t x h g := by
  obtain ⟨A,u,v⟩ := List.mem_flatten.mp q
  obtain ⟨d,_,a,ma,b,mb,c,mc,w,rfl,G,i,J,j,s,r⟩ :=
    (fullSpec ((repLimit p.ok.1 p.fr m.1).2 m.2)).2 A u
  have o := (helperOk m.1).2
  have oa := boundary_odd t _ ma
  have ob := boundary_odd t _ mb
  have oc := boundary_odd t _ mc
  have ed : oddMask (b ^^^ c) = false := by rw [odd_additive _ _,ob,oc];rfl
  have z : a = h ^^^ (b ^^^ c) := eqn_xor (s.trans (.swap _ _ _))
  have l : h ^^^ (b ^^^ c) ∈ core t := z ▸ ma
  clear z
  rcases List.mem_cons.mp (w.mem_iff.mp v) with rfl|v
  · refine ⟨G,i,s.mem_iff.mpr (by simp),_,s.mem_iff.mpr (by simp : b ^^^ c ∈ [h,x,b ^^^ c]),ed,l,?_⟩
    intro y my e
    have n := s.mem_iff.mp my
    simp only [List.mem_cons,List.not_mem_nil,or_false] at n
    rcases n with rfl|rfl|rfl <;> first | rfl | simp_all only [Bool.true_eq_false]
  refine ⟨J,j,r.mem_iff.mpr (by simp at v; rcases v with rfl|rfl <;> simp),_,r.mem_iff.mpr
    (by simp : b ^^^ c ∈ [b,c,b ^^^ c]),ed,l,?_⟩
  intro y my e
  have n := r.mem_iff.mp my
  simp only [List.mem_cons,List.not_mem_nil,or_false] at n
  rcases n with rfl|rfl|rfl <;> first | rfl | simp_all only [Bool.true_eq_false]

theorem unique (p : Duality t F T U) (a : Rich t F h) (b : Rich t F k)
    (v : Pays t x h g) (w : Pays t x k g) : h = k := by
  obtain ⟨_,d,_,_,i,s⟩ := v
  obtain ⟨_,z,m,e,j,_⟩ := w
  have u := s z m e
  subst z
  apply Classical.byContradiction
  intro ne
  apply nonadjacent p.ok.1 p.fr ne ((repLimit p.ok.1 p.fr a.1).2 a.2)
    ((repLimit p.ok.1 p.fr b.1).2 b.2)
  exact List.mem_flatMap.mpr ⟨_,i,List.mem_map.mpr ⟨_,j,by bv_decide⟩⟩

theorem select (p : Duality t F T U) {H : Word} (n : H.Nodup)
    (v : ∀ h ∈ H, Rich t F h ∧ x ∈ (bucket t h).flatten) :
    ∃ W : List Gate, W.Nodup ∧ W ⊆ F ∧ W.length = H.length ∧
      ∀ g ∈ W, ∃ h ∈ H, Pays t x h g := by
  induction H with
  | nil => exact ⟨[],by simp⟩
  | cons h H ih =>
    obtain ⟨a,b⟩ := v h (by simp)
    obtain ⟨g,i,j⟩ := paid p a b
    obtain ⟨no,nd⟩ := List.nodup_cons.mp n
    obtain ⟨W,d,s,l,y⟩ := ih nd (fun u m => v u (List.mem_cons_of_mem _ m))
    refine ⟨g::W,List.nodup_cons.mpr ⟨?_,d⟩,List.cons_subset.mpr ⟨i,s⟩,by simp [l],?_⟩
    · intro m
      obtain ⟨k,u,w⟩ := y g m
      exact no ((unique p a (v k (by simp [u])).1 j w).symm ▸ u)
    intro r mr
    rcases List.mem_cons.mp mr with rfl|m
    · exact ⟨h,by simp,j⟩
    obtain ⟨k,u,w⟩ := y _ m
    exact ⟨k,by simp [u],w⟩

def need (t : Bool) (H : Word) (x : Mask) :=
  (H.filter fun h => (bucket t h).flatten.contains x).length

/-- No gate can pay for two different full helpers at the same boundary signal. -/
theorem bound (p : Duality t F T U) (x : Mask) :
    need t (rich t F) x ≤ degreeAt F x := by
  have nd : (rich t F).Nodup := ((ndOdd p.fr).filter _).filter _
  obtain ⟨W,n,s,l,u⟩ := select (x:=x) p (nd.filter fun h => (bucket t h).flatten.contains x)
    (fun h m => ⟨active (List.mem_filter.mp m).1,List.contains_iff_mem.mp (List.mem_filter.mp m).2⟩)
  unfold need
  rw [← l]
  have c : W.length ≤ (F.filter fun g => (eqn g).contains x).length := by
    apply subLen n
    intro g m
    obtain ⟨_,_,v⟩ := u g m
    exact List.mem_filter.mpr ⟨s m,List.contains_iff_mem.mpr v.1⟩
  apply Nat.le_trans c
  suffices ∀ L : List Gate, (L.filter fun g => (eqn g).contains x).length ≤ degreeAt L x from this F
  intro L
  unfold degreeAt
  induction L with
  | nil => simp
  | cons g L ih =>
    rw [List.flatMap_cons,List.count_append,List.filter_cons]
    split
    · next m => have := List.count_pos_iff.mpr (List.contains_iff_mem.mp m);rw [List.length_cons];omega
    · omega
#print axioms MC.Demand.bound
end MC.Demand
