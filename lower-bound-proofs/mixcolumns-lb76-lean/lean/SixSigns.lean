import ExitBoundary
import GatePath
namespace MC.Cut.Strip.Fold.Triad.TwoHoles
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open TwoGap Triple LastPressure Core.Trim
open MC.Innovations (sums)
open Exterior (subsum)
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g : Gate} {x y z : Mask} {W : Word}
variable {L : List (Nib × Mask)} {U : List Nib} {i j t : Nat}

theorem sumsContains (m : x ∈ W) : x ∈ sums W := by
  induction W with
  | nil => contradiction
  | cons a W ih =>
    apply List.mem_append.mpr
    rcases List.mem_cons.mp m with rfl|v
    · exact .inr (List.mem_map.mpr ⟨0,Innovations.zero W,BitVec.xor_zero⟩)
    exact .inl (ih v)

theorem outsideSpan (h : (sums (x::W)).Nodup) : x ∉ sums W := by
  intro m
  have d := (List.nodup_append.mp h).2.2
  exact d _ m _ (List.mem_map.mpr ⟨0,Innovations.zero W,BitVec.xor_zero⟩) rfl

theorem noThree (h : (sums W).Nodup) (mx : x ∈ W) (my : y ∈ W) (mz : z ∈ W)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (e : x ^^^ y = z) : False := by
  induction W with
  | nil => contradiction
  | cons a W ih =>
    have bad := outsideSpan h
    by_cases r : x = a
    · subst a
      have q := Innovations.add (sumsContains ((List.mem_cons.mp my).resolve_left (Ne.symm xy)))
        (sumsContains ((List.mem_cons.mp mz).resolve_left (Ne.symm xz)))
      rw [show y ^^^ z = x by bv_decide] at q;exact bad q
    have u := (List.mem_cons.mp mx).resolve_left r
    by_cases b : y = a
    · subst a
      have q := Innovations.add (sumsContains u)
        (sumsContains ((List.mem_cons.mp mz).resolve_left (Ne.symm yz)))
      rw [show x ^^^ z = y by bv_decide] at q;exact bad q
    have v := (List.mem_cons.mp my).resolve_left b
    by_cases c : z = a
    · subst a;exact bad (e ▸ Innovations.add (sumsContains u) (sumsContains v))
    exact ih (List.nodup_append.mp h).1 u v ((List.mem_cons.mp mz).resolve_left c)

def atBit (L : List (Nib × Mask)) (i : Nat) :=
  L.filter fun a => a.2.getLsbD i

def reads : List (Nib × Mask) → Nib
  | [] => 0
  | a::as => a.1 ^^^ reads as

theorem readSub (L : List (Nib × Mask)) (i j : Nat) (k : Nib)
    (m : ∀ s : Nib, s &&& k = 0 ↔ s.getLsbD j = false) :
    (subsum L k).getLsbD i = (reads (atBit L i)).getLsbD j := by
  induction L with
  | nil => simp [reads,atBit,subsum]
  | cons a L ih =>
    rcases a with ⟨s,x⟩
    rw [subsum,BitVec.getLsbD_xor,ih]
    unfold atBit at *
    rw [List.filter_cons]
    rw [ite_congr (propext (m s)) (fun _ => rfl) (fun _ => rfl)]
    cases e : x.getLsbD i <;> cases g : s.getLsbD j <;>
      simp [g,e,reads,BitVec.getLsbD_xor]

def columnSig (i : Nat) : Nib :=
  BitVec.ofBool ((row 26).getLsbD i) ++ BitVec.ofBool ((row 18).getLsbD i) ++
  BitVec.ofBool ((row 10).getLsbD i) ++ BitVec.ofBool ((row 2).getLsbD i)

theorem actualReads (a : subsum L 1 = row 2) (b : subsum L 2 = row 10)
    (c : subsum L 4 = row 18) (d : subsum L 8 = row 26) (i : Nat) :
    reads (atBit L i) = columnSig i := by
  have q := readSub L i 0 1 (by native_decide)
  have r := readSub L i 1 2 (by native_decide)
  have s := readSub L i 2 4 (by native_decide)
  have t := readSub L i 3 8 (by native_decide)
  rw [a] at q;rw [b] at r;rw [c] at s;rw [d] at t
  unfold columnSig
  generalize row 2 = u at *
  generalize row 10 = v at *
  generalize row 18 = w at *
  generalize row 26 = y at *
  generalize reads (atBit L i) = z at *
  bv_decide

theorem srcND (h : (sums W).Nodup) : W.Nodup := by
  induction W with
  | nil => simp
  | cons a W ih =>
    exact List.nodup_cons.mpr ⟨fun m => outsideSpan h (sumsContains m),ih (List.nodup_append.mp h).1⟩

theorem pairWitness (h : (sums (L.map Prod.snd)).Nodup)
    (q : reads (atBit L i) = columnSig i)
    (a : columnSig i ∉ ([0,1,2,4,8] : List Nib)) (m : columnSig i ∉ U)
    (e : ∀ a ∈ L, a.1 ∈ [0,1,2,4,8] ∨ a.1 ∈ U) :
    ∃ x ∈ L.map Prod.snd, ∃ y ∈ L.map Prod.snd, x.getLsbD i ∧ y.getLsbD i ∧ x ≠ y := by
  have z : ((atBit L i).map Prod.snd).Nodup :=
    (List.Sublist.map Prod.snd (List.filter_sublist (l:=L) (p:=fun a : Nib × Mask => a.2.getLsbD i))).nodup (srcND h)
  match t : atBit L i with
  | [] =>
    rw [t,reads] at q;exact (a (q ▸ List.mem_cons_self)).elim
  | [w] =>
    have b : w ∈ atBit L i := by simp [t]
    rw [t,reads,reads,show w.1 ^^^ (0 : Nib) = w.1 by bv_decide] at q
    have c := e w (List.mem_filter.mp b).1
    rw [q] at c;exact (c.elim a m).elim
  | w::v::T =>
    have b : w ∈ atBit L i := by simp [t]
    have c : v ∈ atBit L i := by simp [t]
    have k := List.mem_filter.mp b
    have r := List.mem_filter.mp c
    rw [t,List.map_cons,List.map_cons] at z
    exact ⟨_,List.mem_map_of_mem k.1,_,List.mem_map_of_mem r.1,k.2,r.2,
      fun d => (List.nodup_cons.mp z).1 (List.mem_cons.mpr (.inl d))⟩

def axes (t : Nat) := [t,t+8,t+16,t+24]

theorem axisInfo (a : t ∈ [1,2]) (m : i ∈ axes t) :
    (stripe t).getLsbD i ∧
    (∀ z ∈ inputs, z.getLsbD i → z = MC.unit i) ∧
    columnSig i ∉ ([0,1,2,4,8] : List Nib) := by
  have k : [1,2].all (fun t => (axes t).all fun i => (stripe t).getLsbD i &&
      inputs.all (fun z => !z.getLsbD i || z == MC.unit i) &&
      !([0,1,2,4,8] : List Nib).contains (columnSig i)) := by native_decide
  obtain ⟨l,n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp (List.all_eq_true.mp k _ a) _ m)
  obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp l
  refine ⟨x,?_,by simpa using n⟩
  intro z w b;simpa [b] using List.all_eq_true.mp y _ w

theorem fromStage (p : Valid F) (a : t ∈ [1,2]) (m : i ∈ axes t)
    (h : x ∈ stage F) (u : x.getLsbD i) : x = MC.unit i ∨
      ∃ g ∈ F.filter (Joint.used (stage F) t), val g = x := by
  obtain ⟨k,w,_⟩ := axisInfo a m
  rcases List.mem_append.mp ((stageInfo p.fr).2.1 h) with s|s
  · obtain ⟨g,v,rfl⟩ := List.mem_map.mp s
    have ne : val g &&& stripe t ≠ 0 := by
      intro b;have := congrArg (fun x : Mask => x.getLsbD i) b
      simp [k,u] at this
    exact .inr ⟨g,List.mem_filter.mpr ⟨v,Bool.and_eq_true_iff.mpr
      ⟨List.contains_iff_mem.mpr h,bne_iff_ne.mpr ne⟩⟩,rfl⟩
  exact .inl (w x s u)

theorem stagePaid (p : Valid F) (c : Clean F [5,6,7]) (z : (spare F).length = 0)
    (a : t ∈ [1,2]) (m : i ∈ axes t) (h : x ∈ wires F)
    (q : Triple.quiet x) (n : x ∉ primary (col 2)) (u : x.getLsbD i) :
    x = MC.unit i ∨ ∃ g ∈ F.filter (Joint.used (stage F) t), val g = x := by
  apply fromStage p a m _ u
  by_cases b : x ∈ stage F
  · exact b
  have y : ¬(x &&& stripe 1 = 0 ∧ x &&& stripe 2 = 0) := by
    intro j
    have k := (axisInfo a m).1
    have l : x &&& stripe t = 0 := by simp at a;rcases a with rfl|rfl;exact j.1;exact j.2
    have := congrArg (fun x : Mask => x.getLsbD i) l
    simp [k,u] at this
  have t : x ∉ inputs := fun s => b ((stageInfo p.fr).1 s)
  obtain ⟨g,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp h).resolve_right t)
  have e : g ∈ spare F := by
    apply List.mem_filter.mpr;refine ⟨k,decide_eq_true ?_⟩
    simp only [Triple.quiet,Bool.and_eq_true,Bool.not_eq_true',beq_iff_eq] at q
    refine ⟨?_,by simp [q.1],by simp [Triple.stray,q.2],n⟩
    rintro (j|⟨j,f,d⟩)
    · contradiction
    have t := Physical.inside p (by native_decide) c k f d
    have t' : Lens.window j &&& stripe 1 = 0 ∧ Lens.window j &&& stripe 2 = 0 := by
      simp at f;rcases f with rfl|rfl|rfl <;> decide
    unfold seeAt at t;bv_decide
  have := List.length_pos_of_mem e;omega

theorem unitParent (p : Valid F) (a : t ∈ [1,2]) (m : i ∈ axes t)
    (k : Joint.paid F t ≤ 1) (u : g ∈ F.filter (Joint.used (stage F) t))
    (q : (val g).getLsbD i) : g.1 = MC.unit i ∨ g.2 = MC.unit i := by
  obtain ⟨w,b⟩ := List.mem_filter.mp u
  have hv := List.contains_iff_mem.mp (Bool.and_eq_true_iff.mp b).1
  obtain ⟨l,r⟩ := (stageInfo p.fr).2.2.2.1 _ w hv
  obtain ⟨ll,rr⟩ := Core.inputsNonzero p.ok.1 p.fr w
  rw [val,BitVec.getLsbD_xor] at q
  by_cases z : g.1.getLsbD i
  · rcases fromStage p a m l z with e|⟨g',u',v⟩
    · exact .inl e
    have eq := uniqueOne k u u'
    subst g'
    unfold val at v;bv_decide
  have y : g.2.getLsbD i := by simpa [z] using q
  rcases fromStage p a m r y with e|⟨g',u',v⟩
  · exact .inr e
  have eq := uniqueOne k u u'
  subst g'
  unfold val at v;bv_decide

def missed (U : List Nib) (t : Nat) := (axes t).filter fun i => !U.contains (columnSig i)

theorem obstruction (p : Valid F) (c : Clean F [5,6,7]) (z : (spare F).length = 0)
    (a : t ∈ [1,2]) (m : i ∈ axes t) (k : Joint.paid F t ≤ 1)
    (h : (sums (L.map Prod.snd)).Nodup)
    (q : reads (atBit L i) = columnSig i)
    (d : columnSig i ∉ U)
    (e : ∀ a ∈ L, a.1 ∈ [0,1,2,4,8] ∨ a.1 ∈ U)
    (w : ∀ a ∈ L, a.2 ∈ wires F ∧ Triple.quiet a.2 ∧ a.2 ∉ primary (col 2)) :
    MC.unit i ∈ L.map Prod.snd ∧ ∃ g ∈ F.filter (Joint.used (stage F) t),
      val g ∈ L.map Prod.snd ∧ (val g).getLsbD i ∧ val g ≠ MC.unit i := by
  obtain ⟨x,mx,y,my,fx,fy,ne⟩ := pairWitness h q (axisInfo a m).2.2 d e
  have aux {x : Mask} (mx : x ∈ L.map Prod.snd) (fx : x.getLsbD i) :
      x = MC.unit i ∨ ∃ g ∈ F.filter (Joint.used (stage F) t), val g = x := by
    obtain ⟨b,mb,rfl⟩ := List.mem_map.mp mx
    obtain ⟨u,v,r⟩ := w _ mb
    exact stagePaid p c z a m u v r fx
  rcases aux mx fx with u | ⟨g,b,rfl⟩ <;> rcases aux my fy with v | ⟨j,r,rfl⟩
  · exact (ne (u.trans v.symm)).elim
  · subst x;exact ⟨mx,j,r,my,fy,Ne.symm ne⟩
  · subst y;exact ⟨my,g,b,mx,fx,ne⟩
  exact (ne (congrArg val (uniqueOne k b r))).elim

theorem onlyOneMiss (p : Valid F) (c : Clean F [5,6,7]) (z : (spare F).length = 0)
    (a : t ∈ [1,2]) (k : Joint.paid F t ≤ 1)
    (h : (sums (L.map Prod.snd)).Nodup)
    (q : ∀ i, reads (atBit L i) = columnSig i)
    (e : ∀ a ∈ L, a.1 ∈ [0,1,2,4,8] ∨ a.1 ∈ U)
    (w : ∀ a ∈ L, a.2 ∈ wires F ∧ Triple.quiet a.2 ∧ a.2 ∉ primary (col 2)) :
    (missed U t).length ≤ 1 := by
  have nd : (missed U t).Nodup := ((show ∀ t ∈ [1,2], (axes t).Nodup by native_decide) _ a).filter _
  match j : missed U t with
  | [] | [_] => simp
  | n::r::R =>
    rw [j] at nd
    have d : n ≠ r := fun h => (List.nodup_cons.mp nd).1 (by simp [h])
    have m := List.mem_filter.mp (show n ∈ (axes t).filter (fun i => !U.contains (columnSig i)) by change n ∈ missed U t;simp [j])
    have v := List.mem_filter.mp (show r ∈ (axes t).filter (fun i => !U.contains (columnSig i)) by change r ∈ missed U t;simp [j])
    obtain ⟨sn,g,l,mx,u,ng⟩ := obstruction p c z a m.1 k h (q n) (by simpa using m.2) e w
    obtain ⟨sr,b,f,_,y,nb⟩ := obstruction p c z a v.1 k h (q r) (by simpa using v.2) e w
    have bg := uniqueOne k l f
    subst b
    have diff : MC.unit n ≠ MC.unit r := (show ∀ t ∈ [1,2], ∀ n ∈ axes t, ∀ r ∈ axes t,
        n ≠ r → MC.unit n ≠ MC.unit r by native_decide) _ a _ m.1 _ v.1 d
    have hl := unitParent p a m.1 k l u
    have hr := unitParent p a v.1 k l y
    have ey : MC.unit n ^^^ MC.unit r = val g := by unfold val;bv_decide
    exact (noThree h sn sr mx diff (Ne.symm ng) (Ne.symm nb) ey).elim

private def goodOn (U : List Nib) (t : Nat) :=
  (axes t).filter fun i => U.contains (columnSig i)

theorem countSigns (h : (missed U 1).length ≤ 1) (k : (missed U 2).length ≤ 1) :
    6 ≤ U.length := by
  have part (t : Nat) : (goodOn U t).length + (missed U t).length = 4 := by
    have aux (B : List Nat) : (B.filter (fun i => U.contains (columnSig i))).length +
         (B.filter (fun i => !U.contains (columnSig i))).length = B.length := by
      induction B with
      | nil => rfl
      | cons b B ih =>
        rw [List.filter_cons,List.filter_cons]
        cases m : U.contains (columnSig b) <;> simp only [Bool.not_false,Bool.not_true,Bool.false_eq_true,if_true,if_false,List.length_cons] <;> omega
    exact aux (axes t)
  have t := part 1;have u := part 2
  have nd : ((axes 1 ++ axes 2).map columnSig).Nodup := by native_decide
  have sub : List.Sublist (goodOn U 1 ++ goodOn U 2) (axes 1 ++ axes 2) :=
    List.Sublist.append List.filter_sublist List.filter_sublist
  have incl : ((goodOn U 1 ++ goodOn U 2).map columnSig) ⊆ U := by
    intro n m
    obtain ⟨i,v,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp v with a|a <;> exact List.contains_iff_mem.mp (List.mem_filter.mp a).2
  have b := subLen ((sub.map columnSig).nodup nd) incl
  rw [List.length_map,List.length_append] at b;omega

theorem sixSignatures (p : Valid F) (l : F.length ≤ 76) (s : affected F = [0,2,3])
    (r : routedCost F ≤ 96)
    (w : ∀ a ∈ L, a.2 ∈ wires F ∧ Triple.quiet a.2 ∧ a.2 ∉ primary (col 2))
    (h : (sums (L.map Prod.snd)).Nodup)
    (a : subsum L 1 = row 2) (b : subsum L 2 = row 10)
    (c : subsum L 4 = row 18) (d : subsum L 8 = row 26)
    (lu : U.length ≤ 5) (e : ∀ a ∈ L, a.1 ∈ [0,1,2,4,8] ∨ a.1 ∈ U) : False := by
  have cl := cleanOf F (by decide : [5,6,7] ⊆ positions) (show affected F ⊆ [0,2,3] by rw [s];decide) (by native_decide)
  obtain ⟨_,z,_,_,_,_,x,y,_⟩ := tight96 p l s r
  have g := actualReads a b c d
  have v := onlyOneMiss p cl z (t:=1) (by native_decide) x h g e w
  have u := onlyOneMiss p cl z (t:=2) (by native_decide) y h g e w
  have := countSigns v u;omega
end
end MC.Cut.Strip.Fold.Triad.TwoHoles
