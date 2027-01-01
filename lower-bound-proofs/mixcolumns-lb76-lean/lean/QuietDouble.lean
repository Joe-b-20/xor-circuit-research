import QuietSingle
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g : Gate} {x y z : Mask}

variable {h : Gate}

def Solo (F : List Gate) (g : Gate) (x : Mask) :=
    missed F x ∧ stamp F (val g) < stamp F x ∧ easy F (val g ^^^ x) ∧ stamp F (val g ^^^ x) < stamp F x

theorem cross (x y z a b : Code) (n : x ≠ y) (nx : z ≠ x) (ny : z ≠ y)
    (rx : row x) (ry : row y) (rz : row z) (v : b ≠ x ^^^ y)
    (r : row (a ^^^ b)) (p : a ^^^ b ≠ x) (q : a ^^^ b ≠ y) (t : a ^^^ b ≠ z)
    (e : sparse (b ^^^ x) ∨ row (b ^^^ x))
    (f : sparse (b ^^^ y) ∨ row (b ^^^ y))
    (k : sparse (a ^^^ z) ∨ row (a ^^^ z)) (m : b ≠ 0) : False := by
  unfold sparse tri thin row Nib Code at *
  bv_decide

private theorem soloNoCycle (p : Valid F) (r : Solo F g x) (s : Solo F g y) :
    code (val g) ≠ code x ^^^ code y := by
  intro a
  rcases Nat.le_total (stamp F x) (stamp F y) with v|v
  · have e := r.2.2.2
    exact easyDifferent p s.1.1 (show val g ^^^ x ≠ y from fun h => by rw [h] at e;omega)
      r.2.2.1 (by rw [codeXor,a];bv_decide)
  have e := s.2.2.2
  exact easyDifferent p r.1.1 (show val g ^^^ y ≠ x from fun h => by rw [h] at e;omega)
    s.2.2.1 (by rw [codeXor,a];bv_decide)

private theorem clip2 (p : Valid F) (u : ZeroStage F) (a : Solo F g x) :
    sparse (code (val g) ^^^ code x) ∨ row (code (val g) ^^^ code x) := by
  rw [←codeXor]
  exact (clearEasy p u a.2.2.1).imp_right (fun w => goalRow w)

private theorem pick (p : Valid F) (e : ∀ t ∈ F.filter (outside F), t = g ∨ t = h)
    (m : x ∈ wires F) (q : Triple.quiet x) : easy F x ∨ x = val g ∨ x = val h := by
  by_cases u : easy F x
  · exact .inl u
  have n : x ∉ stage F := fun s => u (.inl s)
  have r : x ∉ shortRows := fun s => u (.inr (.inl s))
  have z : code x ≠ 0 := fun s => u (.inr (.inr s))
  have a : x &&& (stripe 4 ||| stripe 5 ||| stripe 6) ≠ 0 := by
    intro h; apply z; unfold code nib; unfold stripe at h; bv_decide
  obtain ⟨d,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp m).resolve_right
    (fun v => n ((stageInfo p.fr).1 v)))
  have v : d ∈ F.filter (outside F) := List.mem_filter.mpr ⟨k,by simp [outside,q,n,r];exact a⟩
  exact .inr ((e d v).imp (congrArg val) (congrArg val))

private theorem nz (j : g ∈ F.filter (outside F)) : code (val g) ≠ 0 := by
  have a := (List.mem_filter.mp j).2
  simp only [outside,Bool.and_eq_true,bne_iff_ne] at a
  have w := a.1.1.2
  unfold code nib; unfold stripe at w;bv_decide

private theorem first (p : Valid F) (j : g ∈ F.filter (outside F))
    (e : ∀ t ∈ F.filter (outside F), t = g ∨ t = h) (w0 : stamp F (val g) ≤ stamp F (val h))
    (n : noise (val g) = false) (u : ZeroStage F) (ma : Solo F g x) (ra : Solo F g y) :
    code x = code y := by
  apply Classical.byContradiction;intro nxy
  obtain ⟨k,a⟩ := List.mem_filter.mp j
  have cn : code (val g) ≠ 0 := by
    simp only [outside,Bool.and_eq_true,bne_iff_ne] at a
    have w := a.1.1.2
    unfold code nib; unfold stripe at w;bv_decide
  have q := soloNoCycle p ma ra
  have m := ma.1
  have r := ra.1
  obtain ⟨sigEq,deny⟩ := clash _ _ _ (goalRow m.1) (goalRow r.1) nxy q (clip2 p u ma) (clip2 p u ra) cn
  have free : Exterior.tag (val g) ∉ Exterior.boundary F := by
    intro b
    rcases sigEq with z|z
    · rw [keyEq n (rowQuiet m.1) z] at b
      exact m.2 (List.mem_filter.mpr ⟨m.1,List.contains_iff_mem.mpr b⟩)
    rw [keyEq n (rowQuiet r.1) z] at b
    exact r.2 (List.mem_filter.mpr ⟨r.1,List.contains_iff_mem.mpr b⟩)
  have early (z : Mask) (j : z ∈ wires F) (q : Triple.quiet z)
      (w : stamp F z < stamp F (val g)) :
      sparse (code z) ∨ row (code z) ∧ code z ≠ code x ∧ code z ≠ code y := by
    have t := (pick p e j q).resolve_right (by
      rintro (a|a) <;> rw [a] at w <;> omega)
    rcases clearEasy p u t with h|h
    · exact .inl h
    have := ma.2.1
    have := ra.2.1
    right
    exact ⟨goalRow h,easyDifferent p m.1 (fun a => by rw [a] at w;omega) t,
      easyDifferent p r.1 (fun a => by rw [a] at w;omega) t⟩
  obtain ⟨l,b⟩ := Flow.parents p k
  obtain ⟨w,v⟩ := stampEarly p.ok.1 p.fr k
  have h := not_or.mp (fun z => free (Exterior.touch p.ok k z))
  exact deny _ _ (early _ l (Classical.byContradiction h.1) w)
    (early _ b (Classical.byContradiction h.2) v) (codeXor _ _)

private theorem play (p : Valid F) (e : ∀ t ∈ F.filter (outside F), t = g ∨ t = h)
    (d : (direct F).length = 0) (m : missed F x) :
    Solo F g x ∨ Solo F h x ∨ code x = code (val g) ^^^ code (val h) := by
  have a : ∃ t ∈ F, val t = x := by
    rcases List.mem_append.mp m.1 with v|v
    · exact Fifth.hasGate p v
    exact Six.hasGate p v
  obtain ⟨t,k,rfl⟩ := a
  have q := not_or.mp (fun h => m.2 (List.mem_filter.mpr ⟨m.1,
    List.contains_iff_mem.mpr (Exterior.touch p.ok k h)⟩))
  obtain ⟨l,r⟩ := Flow.parents p k
  obtain ⟨u,v⟩ := stampEarly p.ok.1 p.fr k
  have n : t.1 ≠ t.2 := by
    intro t'
    have z : val t = 0 := by unfold val;bv_decide
    exact (show (0 : Mask) ∉ shortRows by native_decide) (z ▸ m.1)
  have left (i : Gate) (a : t.1 = val i) (b : easy F t.2) : Solo F i (val t) :=
    ⟨m,by rw [←a];exact u,by rw [←a,show t.1 ^^^ val t = t.2 by unfold val;bv_decide];exact ⟨b,v⟩⟩
  have right (i : Gate) (a : t.2 = val i) (b : easy F t.1) : Solo F i (val t) :=
    ⟨m,by rw [←a];exact v,by rw [←a,show t.2 ^^^ val t = t.1 by unfold val;bv_decide];exact ⟨b,u⟩⟩
  rcases pick p e l (Classical.byContradiction q.1) with a|a|a <;>
    rcases pick p e r (Classical.byContradiction q.2) with b|b|b
  · have t : val t ∈ direct F := directEasy p m.1 k a b
    have := List.length_pos_of_mem t;omega
  · exact .inl (right _ b a)
  · exact .inr (.inl (right _ b a))
  · exact .inl (left _ a b)
  · exact (n (a.trans b.symm)).elim
  · exact .inr (.inr (by rw [val,codeXor,a,b]))
  · exact .inr (.inl (left _ a b))
  · exact .inr (.inr (by rw [val,codeXor,a,b,BitVec.xor_comm]))
  exact (n (a.trans b.symm)).elim

private theorem need (k : (Exterior.captured F shortRows).length ≤ 4)
    (L : List Code) (h : L.length ≤ 3) : ∃ x, missed F x ∧ code x ∉ L := by
  apply Classical.byContradiction;intro n
  have sub : goal ⊆ (Exterior.captured F shortRows).map code ++ L := by
    intro u m
    rw [←goals] at m
    obtain ⟨x,t,rfl⟩ := List.mem_map.mp m
    by_cases a : x ∈ Exterior.captured F shortRows
    · exact List.mem_append_left _ (List.mem_map_of_mem a)
    exact List.mem_append_right _ (Classical.byContradiction (fun z => n ⟨x,⟨t,a⟩,z⟩))
  have := subLen (show goal.Nodup by decide) sub
  rw [show goal.length = 8 by decide,List.length_append,List.length_map] at this
  omega

theorem doubleBound (p : Valid F) (j : g ∈ F.filter (outside F)) (i : h ∈ F.filter (outside F))
    (e : ∀ t ∈ F.filter (outside F), t = g ∨ t = h) (w0 : stamp F (val g) ≤ stamp F (val h))
    (n : noise (val g) = false) (u : ZeroStage F) (d : (direct F).length = 0) :
    5 ≤ (Exterior.captured F shortRows).length := by
  apply Nat.le_of_not_gt;intro k
  have small : (Exterior.captured F shortRows).length ≤ 4 := by omega
  let D := code (val g) ^^^ code (val h)
  let H := hits (code (val h))
  have l : H.length ≤ 2 := two _
  have mem (x : Mask) (s : Solo F h x) : code x ∈ H := by
    refine List.mem_filter.mpr ⟨by rw [←goals];exact List.mem_map_of_mem s.1.1,
      Bool.and_eq_true_iff.mpr ⟨bne_iff_ne.mpr (nz i),?_⟩⟩
    rw [←codeXor];exact easyAvail p s.2.2.1
  obtain ⟨z,mz,kz⟩ := need small (D :: H) (by simp only [List.length_cons];omega)
  obtain ⟨zd,zh⟩ := not_or.mp (fun a => kz (List.mem_cons.mpr a))
  have sz : Solo F g z := (play p e d mz).resolve_right
    (fun a => a.elim (fun v => zh (mem _ v)) zd)
  obtain ⟨o,mo,ko⟩ := need small (code z :: H) (by simp only [List.length_cons];omega)
  obtain ⟨oz,oh⟩ := not_or.mp (fun a => ko (List.mem_cons.mpr a))
  have od : code o = D := ((play p e d mo).resolve_left
    (fun a => oz (first p j e w0 n u a sz))).resolve_left (fun v => oh (mem _ v))
  have pick2 (a : Mask) (b : missed F a) (c : code a ≠ code z) (v : code a ≠ D) : Solo F h a :=
    ((play p e d b).resolve_left (fun s => c (first p j e w0 n u s sz))).resolve_right v
  obtain ⟨x,mx,kx⟩ := need small [code z,D] (by simp)
  obtain ⟨y,my,ky⟩ := need small [code z,D,code x] (by simp)
  simp only [List.mem_cons,List.not_mem_nil,or_false,not_or] at kx ky
  have sx := pick2 x mx kx.1 kx.2
  have sy := pick2 y my ky.1 ky.2.1
  exact cross _ _ _ (code (val g)) (code (val h)) (Ne.symm ky.2.2) (Ne.symm kx.1) (Ne.symm ky.1)
    (goalRow mx.1) (goalRow my.1) (goalRow mz.1) (soloNoCycle p sx sy)
    (show row D from od ▸ goalRow mo.1) (Ne.symm kx.2) (Ne.symm ky.2.1) (Ne.symm zd)
    (clip2 p u sx) (clip2 p u sy) (clip2 p u sz) (nz i)

theorem noEighteen (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    profile F ≠ (0,18,2,0,2,4,0) := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have t := tightPlan ok l s
  intro v
  simp only [profile,Prod.mk.injEq] at v
  obtain ⟨_,_,_,n,a,b,d⟩ := v
  have sn := countNoise F
  have q := fedReadyBound p s t.feed
  have r := t.stage
  have u : ZeroStage F := by unfold ZeroStage;omega
  have z (g : Gate) (j : g ∈ F.filter (outside F)) : noise (val g) = false := by
    obtain ⟨j,k⟩ := List.mem_filter.mp j
    apply Classical.byContradiction;intro v
    have w : g ∈ F.filter (mixed F) := List.mem_filter.mpr ⟨j,
      Bool.and_eq_true_iff.mpr ⟨k,show noise (val g) from by simpa using v⟩⟩
    have := List.length_pos_of_mem w
    rw [noisyCodes,List.length_map] at n;omega
  have e : ∃ g h, F.filter (outside F) = [g,h] := by
    have len : (F.filter (outside F)).length = 2 := by omega
    generalize F.filter (outside F) = L at len ⊢
    match L with
    | [g,h] => exact ⟨_,_,rfl⟩
    | [] | [_] | _::_::_::_ => simp at len
  obtain ⟨g,h,f⟩ := e
  have j : g ∈ F.filter (outside F) := by simp [f]
  have i : h ∈ F.filter (outside F) := by simp [f]
  rcases Nat.le_total (stamp F (val g)) (stamp F (val h)) with w|w
  · have := doubleBound p j i (by simp [f]) w (z _ j) u d;omega
  have := doubleBound p i j (by simp [f]) w (z _ i) u d;omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover



namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short ShortCover
variable {F : List Gate}

def profiles11 : List Profile := [
  (0,15,2,1,3,0,1),
  (0,15,2,1,4,0,0),
  (0,15,2,2,3,0,0),
  (0,15,3,0,4,0,0),
  (0,16,2,0,3,1,1),
  (0,16,2,0,4,0,0),
  (0,16,2,0,4,1,0),
  (0,16,2,1,3,1,0),
  (0,17,2,0,3,2,0),
  (0,20,2,0,0,8,0),
  (1,15,2,0,4,0,0)]


theorem countEleven : profiles11.Nodup ∧ profiles11.length = 11 := by simp [profiles11]
theorem planEleven (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    profile F ∈ profiles11 := by
  have sub : profiles12 ⊆ (0,18,2,0,2,4,0) :: profiles11 := by intro x m; simp [profiles12] at m; simp [profiles11]; grind
  exact (List.mem_cons.mp (sub (planTwelve ok l s))).resolve_left (noEighteen ok l s)
end MC.Cut.Strip.Fold.Triad.QuietRoutes
