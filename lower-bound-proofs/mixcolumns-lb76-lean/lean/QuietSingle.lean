import ProfileFast
namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g : Gate} {x y z : Mask}

def tri (x : Nib) := x = 7 ∨ x = 11 ∨ x = 13 ∨ x = 14
def sparse (x : Code) := thin x ∧ ¬tri ((x >>> 4).truncate 4) ∧ ¬tri ((x >>> 8).truncate 4)
def row (x : Code) := x = 227 ∨ x = 214 ∨ x = 188 ∨ x = 121 ∨ x = 3632 ∨
   x = 3424 ∨ x = 3008 ∨ x = 1936
def sig (x : Code) := (x &&& 240) |||
  ((x ^^^ (x >>> 1) ^^^ (x >>> 2) ^^^ (x >>> 3)) &&& 256)

/-- One outside helper used by two rows without a time cycle has
the same signature as one of those rows. Its own construction
requires a previous row or another helper. -/
theorem clash (t u h : Code) (rt : row t) (ru : row u) (n : t ≠ u)
    (v : h ≠ t ^^^ u) (a : sparse (h ^^^ t) ∨ row (h ^^^ t))
    (b : sparse (h ^^^ u) ∨ row (h ^^^ u)) (nz : h ≠ 0) :
    (sig h = sig t ∨ sig h = sig u) ∧
    ∀ i j : Code, (sparse i ∨ row i ∧ i ≠ t ∧ i ≠ u) →
       (sparse j ∨ row j ∧ j ≠ t ∧ j ≠ u) → h ≠ i ^^^ j := by
  constructor
  · unfold sparse tri thin row sig Nib Code at *;bv_decide
  intro i j a' b'
  unfold sparse tri thin row Nib Code at *;bv_decide

theorem goalRow (m : x ∈ shortRows) : row (code x) := by
  have a : code x ∈ goal := by rw [← goals];exact List.mem_map_of_mem m
  simpa only [goal,List.mem_cons,List.not_mem_nil,or_false] using a

theorem keyEq (u : noise x = false) (v : noise y = false) (s : sig (code x) = sig (code y)) :
    tag x = tag y := by
  simp only [noise,sig,code,nib,tag,stripe,Mask,Code] at *;bv_decide

def ZeroStage (F : List Gate) :=
  (readyRows 5 (MC.Cut.book 5 (stage F))).length +
  (readyRows 6 (MC.Cut.book 6 (stage F))).length = 0

private theorem clearStage (p : Valid F) (h : ZeroStage F) (m : x ∈ stage F) :
    sparse (code x) := by
  have one (i : Nat) (k : i = 5 ∨ i = 6) : ¬tri (nib i x) := by
    intro t
    have existsRow (a : Nib) (s : tri a) : ∃ y ∈ primary (col i), nib i y = a := by
      have r : [5,6].all (fun i => (List.range 16).all (fun z =>
          let b := BitVec.ofNat 4 z
          !(b == 7 || b == 11 || b == 13 || b == 14) ||
          (primary (col i)).any (fun w => nib i w == b))) := by native_decide
      have D := List.all_eq_true.mp (List.all_eq_true.mp r i (by simpa using k)) a.toNat
          (List.mem_range.mpr a.isLt)
      simp only [BitVec.ofNat_toNat,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,List.any_eq_true] at D
      unfold tri at s;grind
    obtain ⟨y,u,v⟩ := existsRow _ t
    have e : y ∈ readyRows i (MC.Cut.book i (stage F)) :=
      List.mem_filter.mpr ⟨u,decide_eq_true (by rw [v];exact booked i m)⟩
    have := List.length_pos_of_mem e
    unfold ZeroStage at h
    rcases k with rfl|rfl <;> omega
  refine ⟨thinStage p m,?_,?_⟩
  · rw [show ((code x >>> 4).truncate 4) = nib 5 x by unfold code Code Nib;bv_decide]
    exact one 5 (.inl rfl)
  rw [show ((code x >>> 8).truncate 4) = nib 6 x by unfold code Code Nib;bv_decide]
  exact one 6 (.inr rfl)

theorem clearEasy (p : Valid F) (h : ZeroStage F) (m : easy F x) :
    sparse (code x) ∨ x ∈ shortRows := by
  rcases m with m|m|m
  · exact .inl (clearStage p h m)
  · exact .inr m
  left;rw [m];unfold sparse thin tri;decide

private theorem easyOnly (p : Valid F) (e : F.filter (outside F) = [g])
    (m : x ∈ wires F) (q : Triple.quiet x) : easy F x ∨ x = val g := by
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
  rw [e] at v
  exact .inr (congrArg val (List.mem_singleton.mp v))

def missed (F : List Gate) (x : Mask) := x ∈ shortRows ∧ x ∉ Exterior.captured F shortRows
private theorem served (p : Valid F) (e : F.filter (outside F) = [g]) (d : (direct F).length = 0)
    (m : missed F x) :
    stamp F (val g) < stamp F x ∧ easy F (val g ^^^ x) ∧ stamp F (val g ^^^ x) < stamp F x := by
  have a : ∃ t ∈ F, val t = x := by
    rcases List.mem_append.mp m.1 with v|v
    · exact Fifth.hasGate p v
    exact Six.hasGate p v
  obtain ⟨t,k,rfl⟩ := a
  have q := not_or.mp (fun h => m.2 (List.mem_filter.mpr ⟨m.1,
    List.contains_iff_mem.mpr (Exterior.touch p.ok k h)⟩))
  obtain ⟨l,r⟩ := Flow.parents p k
  obtain ⟨u,v⟩ := stampEarly p.ok.1 p.fr k
  rcases easyOnly p e l (Classical.byContradiction q.1) with a|a <;>
    rcases easyOnly p e r (Classical.byContradiction q.2) with b|b
  · have t : val t ∈ direct F := directEasy p m.1 k a b
    have := List.length_pos_of_mem t;omega
  · rw [←b,show t.2 ^^^ val t = t.1 by unfold val;bv_decide];exact ⟨v,a,u⟩
  · rw [←a,show t.1 ^^^ val t = t.2 by unfold val;bv_decide];exact ⟨u,b,v⟩
  have z : val t = 0 := by unfold val;bv_decide
  exact ((show (0 : Mask) ∉ shortRows by native_decide) (z ▸ m.1)).elim

private theorem missingTwo (h : (Exterior.captured F shortRows).length ≤ 6) :
    ∃ x y, missed F x ∧ missed F y ∧ code x ≠ code y := by
  have d : shortRows.Nodup := by native_decide
  have n : shortRows.length = 8 := by decide
  have t : ∃ x, missed F x := by
    apply Classical.byContradiction;intro u
    have q := subLen d (ys:=Exterior.captured F shortRows) (fun z m =>
      Classical.byContradiction (fun e => u ⟨z,m,e⟩))
    omega
  obtain ⟨x,m⟩ := t
  apply Classical.byContradiction;intro no
  have q := subLen d (ys:=x::Exterior.captured F shortRows) (by
    intro y j
    apply Classical.byContradiction;intro z
    obtain ⟨a,b⟩ := not_or.mp (fun v => z (List.mem_cons.mpr v))
    apply no;refine ⟨x,y,m,⟨j,b⟩,?_⟩
    have r := List.all_eq_true.mp (show shortRows.all fun x => shortRows.all fun y =>
        decide (y ≠ x → code x ≠ code y) by native_decide) _ m.1
    exact of_decide_eq_true (List.all_eq_true.mp r _ j) a)
  rw [List.length_cons] at q;omega

private theorem noCycle (p : Valid F) (m : missed F x) (n : missed F y)
    (e : F.filter (outside F) = [g]) (d : (direct F).length = 0)
    (z : stamp F x ≤ stamp F y) : code (val g) ≠ code x ^^^ code y := by
  intro q
  obtain ⟨_,a,v⟩ := served p e d m
  have c := easyDifferent p n.1 (show val g ^^^ x ≠ y from fun t => by rw [t] at v;omega) a
  exact c (by rw [codeXor,q];bv_decide)

theorem rowQuiet (m : x ∈ shortRows) : noise x = false :=
  beq_iff_eq.mp (List.all_eq_true.mp (show shortRows.all fun x => noise x == false by native_decide) x m)

theorem lone (p : Valid F) (e : F.filter (outside F) = [g]) (d : (direct F).length = 0)
    (n : noise (val g) = false) (u : ZeroStage F) :
    7 ≤ (Exterior.captured F shortRows).length := by
  apply Nat.le_of_not_gt;intro s
  obtain ⟨x,y,m,r,nxy⟩ := missingTwo (F:=F) (by omega)
  have j : g ∈ F.filter (outside F) := by rw [e];simp
  obtain ⟨k,a⟩ := List.mem_filter.mp j
  have cn : code (val g) ≠ 0 := by
    simp only [outside,Bool.and_eq_true,bne_iff_ne] at a
    have w := a.1.1.2
    unfold code nib; unfold stripe at w;bv_decide
  have q : code (val g) ≠ code x ^^^ code y := by
    rcases Nat.le_total (stamp F x) (stamp F y) with v|v
    · exact noCycle p m r e d v
    rw [BitVec.xor_comm]; exact noCycle p r m e d v
  have clip (z : Mask) (a : missed F z) :
      sparse (code (val g) ^^^ code z) ∨ row (code (val g) ^^^ code z) := by
    rw [←codeXor]
    exact (clearEasy p u (served p e d a).2.1).imp_right (fun w => goalRow w)
  obtain ⟨sigEq,deny⟩ := clash _ _ _ (goalRow m.1) (goalRow r.1) nxy q (clip _ m) (clip _ r) cn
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
    have t := (easyOnly p e j q).resolve_right (fun a => by rw [a] at w;omega)
    rcases clearEasy p u t with h|h
    · exact .inl h
    have := (served p e d m).1
    have := (served p e d r).1
    right
    exact ⟨goalRow h,easyDifferent p m.1 (fun a => by rw [a] at w;omega) t,
      easyDifferent p r.1 (fun a => by rw [a] at w;omega) t⟩
  obtain ⟨l,b⟩ := Flow.parents p k
  obtain ⟨w,v⟩ := stampEarly p.ok.1 p.fr k
  have h := not_or.mp (fun z => free (Exterior.touch p.ok k z))
  exact deny _ _ (early _ l (Classical.byContradiction h.1) w)
    (early _ b (Classical.byContradiction h.2) v) (codeXor _ _)

theorem noNineteen (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    profile F ≠ (0,19,2,0,1,6,0) := by
  have p : Valid F := Core.MinimumValid ⟨ok,fun _ w => Nat.le_trans l (MC.unrestricted76 w)⟩
  have t := tightPlan ok l s
  intro v
  simp only [profile,Prod.mk.injEq] at v
  obtain ⟨_,_,_,n,a,b,d⟩ := v
  have sn := countNoise F
  have e : ∃ g, F.filter (outside F) = [g] := List.length_eq_one_iff.mp (by omega)
  obtain ⟨g,h⟩ := e
  have z : noise (val g) = false := by
    have j : g ∈ F.filter (outside F) := by rw [h];simp
    obtain ⟨j,k⟩ := List.mem_filter.mp j
    apply Classical.byContradiction;intro q
    have u : g ∈ F.filter (mixed F) := List.mem_filter.mpr ⟨j,
      Bool.and_eq_true_iff.mpr ⟨k,show noise (val g) from by simpa using q⟩⟩
    have := List.length_pos_of_mem u
    rw [noisyCodes,List.length_map] at n;omega
  have q := fedReadyBound p s t.feed
  have r := t.stage
  have := lone p h d z (by unfold ZeroStage;omega)
  omega

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover


namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short ShortCover
variable {F : List Gate}

def profiles12 : List Profile := [
  (0,15,2,1,3,0,1),
  (0,15,2,1,4,0,0),
  (0,15,2,2,3,0,0),
  (0,15,3,0,4,0,0),
  (0,16,2,0,3,1,1),
  (0,16,2,0,4,0,0),
  (0,16,2,0,4,1,0),
  (0,16,2,1,3,1,0),
  (0,17,2,0,3,2,0),
  (0,18,2,0,2,4,0),
  (0,20,2,0,0,8,0),
  (1,15,2,0,4,0,0)]


theorem countTwelve : profiles12.Nodup ∧ profiles12.length = 12 := by simp [profiles12]
theorem planTwelve (ok : Computes F) (l : F.length ≤ 76) (s : Plan88 F) :
    profile F ∈ profiles12 := by
  have sub : profiles ⊆ (0,19,2,0,1,6,0) :: profiles12 := by intro x m; simp [profiles] at m; simp [profiles12]; grind
  exact (List.mem_cons.mp (sub (planProfiles ok l s))).resolve_left (noNineteen ok l s)
end MC.Cut.Strip.Fold.Triad.QuietRoutes
