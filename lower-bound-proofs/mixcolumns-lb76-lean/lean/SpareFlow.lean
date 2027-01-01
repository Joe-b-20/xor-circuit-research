import SixAny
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

def aux2 (g : Gate) := Triple.quiet (val g) && (val g &&& in12 != 0) &&
  !(primary (col 2)).contains (val g)

def ordinarySpare (F : List Gate) := ∀ g ∈ spare F, Triple.quiet g.1 ∧ Triple.quiet g.2

theorem auxType (p : Valid F) (cl : Clean F [5,6,7]) (k : g ∈ F) (b : aux2 g) :
    (val g ∈ stage F ∧ (Joint.used (stage F) 1 g ∨ Joint.used (stage F) 2 g)) ∨ g ∈ spare F := by
  simp only [aux2,Bool.and_eq_true,bne_iff_ne,Bool.not_eq_true'] at b
  obtain ⟨⟨q,y⟩,o⟩ := b
  by_cases a : val g ∈ stage F
  · left;refine ⟨a,?_⟩;simp [Joint.used,a];unfold in12 at y;bv_decide
  right
  apply List.mem_filter.mpr;refine ⟨k,decide_eq_true ?_⟩
  simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
  refine ⟨?_,by simp [q.1],by simp [Triple.stray,q.2],by simpa using o⟩
  rintro (j|⟨j,f,d⟩)
  · contradiction
  have t := Physical.inside p (by decide) cl k f d
  have t' : Lens.window j &&& in12 = 0 := by
    simp at f;rcases f with rfl|rfl|rfl <;> decide
  unfold seeAt at t;bv_decide

theorem auxCount (p : Valid F) (cl : Clean F [5,6,7]) :
    (F.filter aux2).length ≤ (bank F).length := by
  unfold bank;rw [List.length_map]
  apply subLen ((gatesND p.fr).filter _)
  intro g m
  obtain ⟨k,b⟩ := List.mem_filter.mp m
  rcases auxType p cl k b with ⟨_,h|h⟩|h
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl (List.mem_filter.mpr ⟨k,h⟩))))
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inr (List.mem_filter.mpr ⟨k,h⟩))))
  exact List.mem_append.mpr (.inr h)

theorem auxParents (p : Valid F) (cl : Clean F [5,6,7]) (sp : ordinarySpare F)
    (k : g ∈ F) (b : aux2 g) : Triple.quiet g.1 ∧ Triple.quiet g.2 := by
  rcases auxType p cl k b with ⟨a,_⟩|h
  · have n := bne_iff_ne.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).2
    obtain ⟨u,v,t,w⟩ := hotParents p k a n
    have d := localHot p u t
    have e := localHot p v w
    unfold Triple.quiet act Triple.high stripe
    unfold in12 stripe at d e
    simp only [beq_iff_eq,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq]
    bv_decide
  exact sp g h

private def narrow (x : Mask) := x &&& in12
private def seed (a x : Mask) := x = 0 ∨ x = 0x02 ∨ x = 0x0200 ∨ x = 0x020000 ∨
    x = 0x02000000 ∨ x = 0x04 ∨ x = 0x0400 ∨ x = 0x040000 ∨ x = 0x04000000 ∨
    thin2 x ∧ x ≠ a

private theorem forbidden (a x y b c d e : Mask)
    (h : thin2 a) (u : seed a b) (v : seed a c)
    (r : seed a d ∨ d = b ^^^ c) (w : seed a e ∨ e = b ^^^ c)
    (f : seed a x ∨ x = b ^^^ c ∨ x = d ^^^ e)
    (g : seed a y ∨ y = b ^^^ c ∨ y = d ^^^ e) : x ^^^ y ≠ a := by
  unfold seed thin2 at *
  bv_decide

private theorem sourceOrSeed {a : Mask} (mx : x ∈ wires F) (q : Triple.quiet x)
    (d : stamp F x < stamp F a) :
    seed a (narrow x) ∨ ∃ g ∈ F.filter aux2, val g = x := by
  by_cases m : x ∈ primary (col 2)
  · have k := cases2 m
    have e : narrow x = x := by unfold narrow in12 stripe;bv_decide
    rw [e];left
    have ne : x ≠ a := by intro e;subst a;omega
    unfold seed thin2;bv_decide
  by_cases n : narrow x = 0
  · exact .inl (.inl n)
  rcases List.mem_append.mp mx with z|z
  · obtain ⟨g,k,rfl⟩ := List.mem_map.mp z
    right;refine ⟨g,List.mem_filter.mpr ⟨k,?_⟩,rfl⟩
    unfold narrow at n;simp [aux2,q,m];exact n
  have tab : inputs.all (fun y => decide (narrow y = 0 ∨ narrow y = 0x02 ∨ narrow y = 0x0200 ∨
      narrow y = 0x020000 ∨ narrow y = 0x02000000 ∨ narrow y = 0x04 ∨ narrow y = 0x0400 ∨
      narrow y = 0x040000 ∨ narrow y = 0x04000000)) := by native_decide
  have h := of_decide_eq_true (List.all_eq_true.mp tab _ z)
  left;unfold seed;grind

private theorem padTwo {A : List Gate} (m : A.length ≤ 2) :
    ∃ x y : Mask, stamp F x ≤ stamp F y ∧
    (x = 0 ∨ ∃ g ∈ A, val g = x) ∧ (y = 0 ∨ ∃ g ∈ A, val g = y) ∧
    ∀ g ∈ A, val g = x ∨ val g = y := by
  match A with
  | [] => exact ⟨0,0,(Nat.le_refl _),.inl rfl,.inl rfl,by simp⟩
  | [a] => exact ⟨val a,val a,(Nat.le_refl _),.inr ⟨a,by simp,rfl⟩,.inr ⟨a,by simp,rfl⟩,by simp⟩
  | [a,b] =>
    by_cases h : stamp F (val a) ≤ stamp F (val b)
    · exact ⟨_,_,h,.inr ⟨a,by simp,rfl⟩,.inr ⟨b,by simp,rfl⟩,by simp⟩
    exact ⟨val b,val a,by omega,.inr ⟨b,by simp,rfl⟩,.inr ⟨a,by simp,rfl⟩,by simp⟩
  | _::_::_::_ => simp at m

private theorem formed (p : Valid F) (cl : Clean F [5,6,7]) (sp : ordinarySpare F)
    {a x : Mask} {P : Mask → Prop} (xg : x = 0 ∨ ∃ g ∈ F.filter aux2, val g = x)
    (h : stamp F x < stamp F a)
    (u : ∀ y, seed a y → P y)
    (b : ∀ g ∈ F.filter aux2, stamp F (val g) < stamp F x → P (narrow (val g))) :
    ∃ c d, P c ∧ P d ∧ narrow x = c ^^^ d := by
  rcases xg with rfl|⟨g,m,rfl⟩
  · exact ⟨0,0,u 0 (.inl rfl),u 0 (.inl rfl),by simp [narrow]⟩
  have one {y} (l : y ∈ wires F) (q : Triple.quiet y) (r : stamp F y < stamp F (val g)) :
      P (narrow y) := by
    rcases sourceOrSeed l q (Nat.lt_trans r h) with e|⟨v,f,rfl⟩
    · exact u _ e
    exact b _ f r
  obtain ⟨k,t⟩ := List.mem_filter.mp m
  obtain ⟨l,r⟩ := auxParents p cl sp k t
  obtain ⟨a1,a2⟩ := Flow.parents p k
  obtain ⟨b1,b2⟩ := stampEarly p.ok.1 p.fr k
  exact ⟨_,_,one a1 l b1,one a2 r b2,by unfold narrow val;bv_decide⟩

theorem quietExits (p : Valid F) (cl : Clean F [5,6,7]) (sp : ordinarySpare F)
    (cap : (F.filter aux2).length ≤ 2) : primary (col 2) ⊆ (exits2 F).map val := by
  intro a ma
  obtain ⟨g,k,rfl⟩ := hasGate p ma
  apply List.mem_map_of_mem;apply exitOf k ma
  intro q
  obtain ⟨x,y,d,u,v,w⟩ := padTwo (F:=F) cap
  let z := val g
  obtain ⟨b,c,r,s,t⟩ : ∃ b c, seed z b ∧ seed z c ∧
      (stamp F x < stamp F z → narrow x = b ^^^ c) := by
    by_cases h : stamp F x < stamp F z
    · obtain ⟨b,c,r,s,t⟩ := formed p cl sp (P:=seed z) u h (fun _ e => e) (by
        intro j m f;rcases w _ m with l|l <;> rw [l] at f <;> omega)
      exact ⟨b,c,r,s,fun _ => t⟩
    exact ⟨0,0,.inl rfl,.inl rfl,fun a => (h a).elim⟩
  obtain ⟨i,j,e,f,h⟩ : ∃ i j, (seed z i ∨ i = b ^^^ c) ∧ (seed z j ∨ j = b ^^^ c) ∧
      (stamp F y < stamp F z → narrow y = i ^^^ j) := by
    by_cases h : stamp F y < stamp F z
    · obtain ⟨i,j,e,f,w⟩ := formed p cl sp (P:=fun n => seed z n ∨ n = b ^^^ c) v h
        (fun _ e => .inl e) (by
          intro j m f;rcases w _ m with l|l
          · rw [l];exact .inr (t (by omega))
          rw [l] at f;omega)
      exact ⟨i,j,e,f,fun _ => w⟩
    exact ⟨0,0,.inl (.inl rfl),.inl (.inl rfl),fun a => (h a).elim⟩
  have gen {n} (m : n ∈ wires F) (a : Triple.quiet n) (l : stamp F n < stamp F z) :
      seed z (narrow n) ∨ narrow n = b ^^^ c ∨ narrow n = i ^^^ j := by
    rcases sourceOrSeed m a l with r|⟨g',m',rfl⟩
    · exact .inl r
    rcases w _ m' with q|q <;> rw [q] at l ⊢
    · exact .inr (.inl (t l))
    exact .inr (.inr (h l))
  obtain ⟨a1,a2⟩ := Flow.parents p k
  obtain ⟨b1,b2⟩ := stampEarly p.ok.1 p.fr k
  apply forbidden z _ _ _ _ _ _ (cases2 ma) r s e f (gen a1 q b1)
    (gen a2 ((quietSame2 ma).symm.trans q) b2)
  have := cases2 ma
  unfold narrow in12 stripe z
  unfold val at *
  bv_decide
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
