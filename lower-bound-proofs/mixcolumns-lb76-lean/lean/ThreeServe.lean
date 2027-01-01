import SatThree
import QuietDouble

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical Core.Trim Exterior
set_option maxHeartbeats 5500000
set_option maxRecDepth 18000
noncomputable section
variable {F : List Gate} {g h k : Gate} {t u v : Code} {x y : Mask}

def helper (F : List Gate) := F.filter (plain F)
def C (u v t : Code) := t = u ∨ t = v ∨ t = u ^^^ v

theorem shape (p : Valid F) (z : ZeroStage F) (j : Solo F g x) :
    sparse (code (val g) ^^^ code x) ∨ row (code (val g) ^^^ code x) := by
  rw [←codeXor]
  exact (clearEasy p z j.2.2.1).imp_right goalRow

private theorem noCycle (p : Valid F) (r : Solo F g x) (s : Solo F g y) :
    code (val g) ≠ code x ^^^ code y := by
  intro a
  rcases Nat.le_total (stamp F x) (stamp F y) with w|w
  · have e := r.2.2.2
    exact easyDifferent p s.1.1 (show val g ^^^ x ≠ y from fun h => by rw [h] at e;omega)
      r.2.2.1 (by rw [codeXor,a];bv_decide)
  have e := s.2.2.2
  exact easyDifferent p r.1.1 (show val g ^^^ y ≠ x from fun h => by rw [h] at e;omega)
    s.2.2.1 (by rw [codeXor,a];bv_decide)

private theorem rowDiff {a b c : Code} (r : row a) (s : row b)
    (u : row (c ^^^ a)) (v : row (c ^^^ b)) (ne : c ≠ 0)
    (nc : c ≠ a ^^^ b) : a = b := by
  unfold row Code at *;bv_decide

theorem helperData (m : g ∈ helper F) :
    g ∈ F ∧ Triple.quiet (val g) ∧ noise (val g) = false ∧ code (val g) ≠ 0 := by
  obtain ⟨j,b⟩ := List.mem_filter.mp m
  simp only [plain,outside,Bool.and_eq_true,Bool.not_eq_true',bne_iff_ne] at b
  refine ⟨j,b.1.1.1.1,b.2,?_⟩
  have := b.1.1.1.2
  unfold code nib; unfold stripe at this; bv_decide

theorem selector (p : Valid F) (z : ZeroStage F) (m : g ∈ helper F) :
    ∃ a, ∀ x, Solo F g x → solo (code (val g)) a (code x) := by
  by_cases h : ∃ y, Solo F g y ∧ row (code (val g) ^^^ code y)
  · obtain ⟨y,w,v⟩ := h
    refine ⟨code y,fun x j => (shape p z j).imp_right (fun b => ⟨b,?_⟩)⟩
    exact rowDiff (goalRow w.1.1) (goalRow j.1.1) v b
      (helperData m).2.2.2 (noCycle p w j)
  exact ⟨0,fun x j => .inl ((shape p z j).resolve_right (fun b => h ⟨x,j,b⟩))⟩

private theorem classify (p : Valid F) (w : x ∈ wires F) (q : Triple.quiet x)
    (n : noise x = false) : easy F x ∨ ∃ g ∈ helper F, val g = x := by
  by_cases e : easy F x
  · exact .inl e
  have st : x ∉ stage F := fun s => e (.inl s)
  have r : x ∉ shortRows := fun s => e (.inr (.inl s))
  have z : code x ≠ 0 := fun s => e (.inr (.inr s))
  have u : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    intro j; apply z; unfold code nib; unfold stripe at j; bv_decide
  obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((List.mem_append.mp w).resolve_right
    (fun h => st ((stageInfo p.fr).1 h)))
  exact .inr ⟨g,List.mem_filter.mpr ⟨m,by simp [plain,n,outside,q,st,r];exact u⟩,rfl⟩

theorem noiseXor (h : noise (val g) = false) : noise g.1 = noise g.2 := by
  unfold noise val at *;bv_decide

structure Extras (F : List Gate) (u v : Code) : Prop where
  cap : ∀ x ∈ Exterior.captured F shortRows, C u v (code x)
  mix : ∀ x ∈ noisyCodes F, C u v x

theorem extras (F : List Gate)
    (l : (Exterior.captured F shortRows).length + (noisyCodes F).length ≤ 2) :
    ∃ u v, Extras F u v := by
  let L := (Exterior.captured F shortRows).map code ++ noisyCodes F
  have q : L.length ≤ 2 := by simpa [L] using l
  have e : ∃ a b : Code, ∀ x ∈ L, C a b x := by
    match L with
    | [] => exact ⟨0,0,by simp⟩
    | [a] => exact ⟨a,0,by simp [C]⟩
    | [a,b] => exact ⟨a,b,by simp [C]⟩
    | _::_::_::_ => simp at q
  obtain ⟨u,v,h⟩ := e
  exact ⟨u,v,fun x m => h _ (List.mem_append_left _ (List.mem_map_of_mem m)),
    fun x m => h _ (List.mem_append_right _ m)⟩

theorem fromMixed (p : Valid F) (e : Extras F u v) (j : g ∈ F)
    (a : Triple.quiet g.1) (b : Triple.quiet g.2)
    (s : noise g.1) (t : noise g.2) (n : code (val g) ≠ 0) : C u v (code (val g)) := by
  obtain ⟨l,r⟩ := Flow.parents p j
  have x := (noisy p l a s).imp_left (e.mix _)
  have y := (noisy p r b t).imp_left (e.mix _)
  unfold val at n ⊢; rw [codeXor] at n ⊢
  unfold C at *;bv_decide

theorem serve (p : Valid F) (d : (direct F).length = 0) (e : Extras F u v)
    (mem : t ∈ goal) :
    C u v t ∨ (∃ g ∈ helper F, ∃ x, Solo F g x ∧ code x = t) ∨
      ∃ g ∈ helper F, ∃ h ∈ helper F, t = code (val g) ^^^ code (val h) := by
  have nz : t ≠ 0 := fun r => (show (0 : Code) ∉ goal by decide) (r ▸ mem)
  rw [←goals] at mem
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mem
  have a : ∃ g ∈ F, val g = x := by
    rcases List.mem_append.mp m with h|h
    · exact Fifth.hasGate p h
    exact Six.hasGate p h
  obtain ⟨g,j,rfl⟩ := a
  by_cases hit : val g ∈ Exterior.captured F shortRows
  · exact .inl (e.cap _ hit)
  have q : Triple.quiet g.1 ∧ Triple.quiet g.2 := by
    have := not_or.mp (fun v => hit (List.mem_filter.mpr
      ⟨m,List.contains_iff_mem.mpr (Exterior.touch p.ok j v)⟩))
    grind
  by_cases w : noise g.1 = true
  · exact .inl (fromMixed p e j q.1 q.2 w ((noiseSame m).symm.trans w) nz)
  have w' : noise g.1 = false := by simpa using w
  obtain ⟨l,r⟩ := Flow.parents p j
  obtain ⟨a,b⟩ := stampEarly p.ok.1 p.fr j
  right
  rcases classify p l q.1 w' with h|⟨k,h,hk⟩ <;>
    rcases classify p r q.2 ((noiseSame m).symm.trans w') with t|⟨o,t,ho⟩
  · have i : val g ∈ direct F := directEasy p m j h t
    have := List.length_pos_of_mem i;omega
  · have eq : val o ^^^ val g = g.1 := by rw [ho,val];bv_decide
    exact .inl ⟨o,t,_,⟨⟨m,hit⟩,by rwa [ho],by rwa [eq],by rwa [eq]⟩,rfl⟩
  · have eq : val k ^^^ val g = g.2 := by rw [hk,val];bv_decide
    exact .inl ⟨k,h,_,⟨⟨m,hit⟩,by rwa [hk],by rwa [eq],by rwa [eq]⟩,rfl⟩
  exact .inr ⟨k,h,o,t,by rw [hk,ho];exact codeXor _ _⟩

theorem firstFew (p : Valid F) (z : ZeroStage F) (e : Extras F u v)
    (m : g ∈ helper F) (early : ∀ h ∈ helper F, stamp F (val g) ≤ stamp F (val h)) :
    C u v (code (val g)) ∨ ∃ t, ∀ x, Solo F g x → t = code x := by
  obtain ⟨j,_,n,k⟩ := helperData m
  by_cases i : C u v (code (val g))
  · exact .inl i
  right
  by_cases s : ∃ y, Solo F g y
  case neg => exact ⟨0,fun _ h => False.elim (s ⟨_,h⟩)⟩
  obtain ⟨x,r⟩ := s
  refine ⟨code x,?_⟩
  intro y s
  apply Classical.byContradiction
  intro ne
  obtain ⟨eq,bad⟩ := clash _ _ _ (goalRow r.1.1) (goalRow s.1.1) ne
    (noCycle p r s) (shape p z r) (shape p z s) k
  have free : Exterior.tag (val g) ∉ Exterior.boundary F := by
    intro h
    rcases eq with h'|h'
    · rw [keyEq n (rowQuiet r.1.1) h'] at h
      exact r.1.2 (List.mem_filter.mpr ⟨r.1.1,List.contains_iff_mem.mpr h⟩)
    rw [keyEq n (rowQuiet s.1.1) h'] at h
    exact s.1.2 (List.mem_filter.mpr ⟨s.1.1,List.contains_iff_mem.mpr h⟩)
  have q : Triple.quiet g.1 ∧ Triple.quiet g.2 := by
    have := not_or.mp (fun v => free (Exterior.touch p.ok j v))
    grind
  have a : noise g.1 = false := by
    apply Bool.eq_false_iff.mpr
    intro b
    exact i (fromMixed p e j q.1 q.2 b ((noiseXor n).symm.trans b) k)
  have small (x' : Mask) (f : x' ∈ wires F) (l : Triple.quiet x') (d : noise x' = false)
      (w : stamp F x' < stamp F (val g)) :
      sparse (code x') ∨ row (code x') ∧ code x' ≠ code x ∧ code x' ≠ code y := by
    have t := (classify p f l d).resolve_right (by
      rintro ⟨b,k,rfl⟩; exact Nat.not_le_of_gt w (early _ k))
    rcases clearEasy p z t with h|h
    · exact .inl h
    have := r.2.1
    have := s.2.1
    exact .inr ⟨goalRow h,easyDifferent p r.1.1 (fun q => by rw [q] at w;omega) t,
      easyDifferent p s.1.1 (fun q => by rw [q] at w;omega) t⟩
  obtain ⟨l,f⟩ := Flow.parents p j
  obtain ⟨b,c⟩ := stampEarly p.ok.1 p.fr j
  exact bad _ _ (small _ l q.1 a b) (small _ f q.2 ((noiseXor n).symm.trans a) c) (codeXor _ _)
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover.Three
