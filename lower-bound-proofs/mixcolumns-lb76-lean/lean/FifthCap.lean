import QuietRank
namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim

theorem noLow (p : Routes.Valid F) (c : Clean F [2,6,7]) (l : Joint.paid F 4 ≤ 2)
    (w : fees F + (outside F).length ≤ 12) : False := by
  have v : 11 ≤ fees F := Six.eleven p
  have no : fees F = 11 → ∀ a, ¬noise F a := by
    intro k a r
    obtain ⟨x,m,j,q,_⟩ := r
    exact q (Six.avoidsFive p (Nat.le_of_eq k) m j)
  have alt {a : Mask} := alternatives (a:=a) p c (by omega) (by omega)
  obtain ⟨a,ma,b,mb,ne,ha,hb,hd⟩ := twoHoles p (by omega)
  by_cases z : (outside F).length = 0
  · have e : ∀ a, ¬useOne F a := by
      rintro i ⟨g,u,_⟩
      have := List.length_pos_of_mem u;omega
    obtain ⟨x,i,j,r,f⟩ := (alt ma ha).resolve_right (e a)
    obtain ⟨y,k,n,o,g⟩ := (alt mb hb).resolve_right (e b)
    have eq := lineFive p (show fees F ≤ 12 by omega) i j k n r o
    have d := f.symm.trans (eq.trans g)
    have := cases5 ma
    have := cases5 mb
    unfold stripe at d;bv_decide
  obtain ⟨g,i,r,y,d,f,e⟩ := (alt ma ha).resolve_left (no (by omega) a)
  obtain ⟨j,k,_,x,q,t',e'⟩ := (alt mb hb).resolve_left (no (by omega) b)
  have eq := uniqueOne (G:=outside F) (by omega) i k
  subst j
  by_cases m : y = b
  · rw [m] at f
    have ex : x ≠ a := by intro eq;rw [eq] at t';omega
    have hd' : hole F (b ^^^ a) := by rw [BitVec.xor_comm];exact hd
    exact twoUse mb ma (Ne.symm ne) e' e ex r hd' q d
  exact twoUse ma mb ne e e' m r hd d q

theorem holes4 (p : Routes.Valid F) (l : Joint.paid F 4 = 0) (m : a ∈ primary (col 5)) :
    hole F a ∧ ∀ b ∈ primary (col 5), a ≠ b → hole F (a ^^^ b) := by
  have t : ∀ d : Dict, MC.Cut.cost d ≤ 0 →
      (primary (col 5)).all (fun a => !(MC.Cut.inside (nib 4 (a &&& stripe 4)) d) &&
      (primary (col 5)).all (fun b => decide (a ≠ b →
      ¬MC.Cut.inside (nib 4 ((a ^^^ b) &&& stripe 4)) d))) = true := by native_decide
  have v := List.all_eq_true.mp (t _ (Nat.le_trans (Bundle.entryPrice p.fr (i:=4) (by decide))
    (Nat.le_of_eq l))) _ m
  simp only [Bool.and_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,List.all_eq_true,decide_eq_true_eq] at v
  exact ⟨fun j => v.1 (booked 4 j),fun b s n j => v.2 b s n (booked 4 j)⟩

def one (F : List Gate) (a : Mask) (g : Gate) :=
    val g ≠ 0 ∧ ∃ y, fits F y ∧ stamp F y < stamp F a ∧ a = val g ^^^ y

def double (F : List Gate) (a : Mask) := ∃ g ∈ outside F, ∃ h ∈ outside F, g ≠ h ∧ a = val g ^^^ val h

theorem oneUnique (p : Routes.Valid F) (l : Joint.paid F 4 = 0)
    (ma : a ∈ primary (col 5)) (mb : b ∈ primary (col 5)) (s : one F a g) (t : one F b g) : a = b := by
  apply Classical.byContradiction; intro ne
  have hd := (holes4 p l ma).2 b mb ne
  obtain ⟨r,y,d,f,e⟩ := s
  obtain ⟨_,x,q,t',e'⟩ := t
  by_cases m : y = b
  · rw [m] at f
    have ex : x ≠ a := by intro eq;rw [eq] at t';omega
    have hd' : hole F (b ^^^ a) := by rw [BitVec.xor_comm];exact hd
    exact twoUse mb ma (Ne.symm ne) e' e ex r hd' q d
  exact twoUse ma mb ne e e' m r hd d q

theorem doubleUnique (l : (outside F).length ≤ 2) (s : double F a) (t : double F b) : a = b := by
  obtain ⟨g,m,h,n,q,rfl⟩ := s
  obtain ⟨u,v,w,f,j,rfl⟩ := t
  have same : ∀ z ∈ outside F, z = g ∨ z = h := by
    intro z k
    apply Classical.byContradiction;intro a
    have := subLen (xs:=[z,g,h]) (ys:=outside F) (by simp [q,a]) (by simp [m,n,k])
    simp at this;omega
  rcases same _ v with rfl|rfl <;> rcases same _ f with rfl|rfl <;>
    first | contradiction | rfl | exact BitVec.xor_comm ..

theorem broad (p : Routes.Valid F) (c : Clean F [2,6,7])
    (m : a ∈ primary (col 5)) (h : hole F a) :
    (TailRank.marked F a ∧ 11 < fees F) ∨ useOne F a ∨ double F a := by
  obtain ⟨g,t,rfl⟩ := hasGate p m
  obtain ⟨u,v⟩ := Flow.parents p t
  obtain ⟨j,k⟩ := Core.inputsNonzero p.ok.1 p.fr t
  obtain ⟨b,d⟩ := stampEarly p.ok.1 p.fr t
  have tab : (primary (col 5)).all (fun x => Six.quiet x && x &&& stripe 5 != 0) := by native_decide
  obtain ⟨q,n⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp tab _ m)
  have hit := bne_iff_ne.mp n
  have same : Six.quiet g.1 = Six.quiet g.2 := by
    simp only [Six.quiet,Six.act,Six.high,val,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq] at q
    have e1 : g.1 &&& (stripe 0 ||| stripe 3) = g.2 &&& (stripe 0 ||| stripe 3) := by bv_decide
    have e2 : g.1 &&& stripe 7 = g.2 &&& stripe 7 := by bv_decide
    unfold Six.quiet Six.act Six.high;rw [e1,e2]
  by_cases y : Six.quiet g.1 = true
  · right
    rcases fitsOrSpare p c u y with f|⟨i,r,e⟩ <;>
      rcases fitsOrSpare p c v (same ▸ y) with f'|⟨i',r',e'⟩
    · exact (needOne m rfl j k h f f').elim
    · exact .inl ⟨i',r',e'.symm ▸ k,_,f,b,by rw [e',BitVec.xor_comm];rfl⟩
    · exact .inl ⟨i,r,e.symm ▸ j,_,f',d,by rw [e];rfl⟩

    right
    refine ⟨i,r,i',r',?_,by rw [e,e'];rfl⟩
    intro eq;subst i'
    exact hit (by unfold val;bv_decide)
  left
  have z : Six.quiet g.2 ≠ true := fun f => y (same.trans f)
  refine ⟨TailRank.pairMarked p u y v z,?_⟩
  apply Nat.lt_of_not_ge;intro low
  have x1 := Six.avoidsFive p low u y
  have x2 := Six.avoidsFive p low v z
  exact hit (by unfold val;bv_decide)

theorem noisyUnique (p : Routes.Valid F) (w : fees F ≤ 12)
    (ma : a ∈ primary (col 5)) (mb : b ∈ primary (col 5)) (s : noise F a) (t : noise F b) : a = b := by
  obtain ⟨x,i,j,r,f⟩ := s
  obtain ⟨y,k,n,o,g⟩ := t
  have eq := lineFive p w i j k n r o
  have d := f.symm.trans (eq.trans g)
  have := cases5 ma
  have := cases5 mb
  unfold stripe at d;bv_decide

def chooseMask (A : Mask → Prop) : Mask :=
  if h : ∃ x ∈ primary (col 5), A x then Classical.choose h else 0

theorem chooseEq (A : Mask → Prop)
    (u : ∀ a ∈ primary (col 5), ∀ b ∈ primary (col 5), A a → A b → a = b)
    (ma : a ∈ primary (col 5)) (t : A a) : chooseMask A = a := by
  have h : ∃ x ∈ primary (col 5), A x := ⟨a,ma,t⟩
  rw [chooseMask,dif_pos h]
  exact u _ (Classical.choose_spec h).1 _ ma (Classical.choose_spec h).2 t

theorem payThree (p : Routes.Valid F) (l : Joint.paid F 4 = 0) (v : (outside F).length ≤ 2)
    (A : Mask → Prop) (unique : ∀ a ∈ primary (col 5), ∀ b ∈ primary (col 5), A a → A b → a = b)
    (r : ∀ a ∈ primary (col 5), A a ∨ useOne F a) : False := by
  let U := fun g => chooseMask (fun a => one F a g)
  have sub : primary (col 5) ⊆ chooseMask A :: (outside F).map U := by
    intro a ma
    rcases r a ma with s|⟨g,m,t⟩
    · exact List.mem_cons.mpr (.inl (chooseEq A unique ma s).symm)
    refine List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨g,m,?_⟩))
    exact chooseEq _ (fun _ i _ j => oneUnique p l i j) ma t
  have h := subLen (by native_decide : (primary (col 5)).Nodup) sub
  rw [show (primary (col 5)).length = 4 by native_decide,List.length_cons,List.length_map] at h
  omega

theorem tail035plus (p : Routes.Valid F) (c : Clean F [2,6,7]) : 78 ≤ F.length := by
  apply Nat.le_of_not_gt; intro s
  have w := TwoGap.price035 p c
  have v : 11 ≤ fees F := Six.eleven p
  have l : Joint.paid F 4 = 0 := by
    apply Classical.byContradiction;intro h
    exact noLow p c (by omega) (by omega)
  by_cases z : fees F ≤ 11
  · apply payThree p l (by omega) (double F) (fun _ _ _ _ => doubleUnique (by omega))
    intro a ma
    exact ((broad p c ma (holes4 p l ma).1).resolve_left (fun t => by have := t.2;omega)).symm
  by_cases j : fees F ≤ 12
  · apply payThree p l (by omega) (noise F) (fun _ i _ k => noisyUnique p j i k)
    exact fun a ma => alternatives p c (by omega) j ma (holes4 p l ma).1
  have mark : ∀ a ∈ primary (col 5), TailRank.marked F a := by
    intro a ma
    rcases broad p c ma (holes4 p l ma).1 with m | ⟨g,k,_⟩ | ⟨g,k,_⟩
    · exact m.1
    · have := List.length_pos_of_mem k;omega
    have := List.length_pos_of_mem k;omega
  exact TailRank.threeImpossible p (by omega) (mark _ (by native_decide))
    (mark _ (by native_decide)) (mark _ (by native_decide))
#print axioms tail035plus
end
end MC.Cut.Strip.Fold.Triad.Fifth
