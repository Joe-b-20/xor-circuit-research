import SupplySixteen
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open MC.Innovations (sums)
set_option maxHeartbeats 5000000
set_option maxRecDepth 11000
variable {G : List Gate} {I : Word} {x y z : Mask}

-- The two corrections are independent. They vanish on the required even columns.
def pt (u : V) (x : Mask) := point x ^^^ (if even (nib 7 x) then 0 else (u &&& 112))
def tail2 (v x : Mask) := (x &&& stripe 2) ^^^ (if even (nib 2 x) then 0 else v)
def bill (u : V) (v x : Mask) := pt u x != 0 || tail2 v x != 0
def live (u : V) (v : Mask) (g : Gate) := bill u v g.1 && bill u v g.2

theorem addPt (u : V) (x y : Mask) : pt u (x ^^^ y) = pt u x ^^^ pt u y := by
  simp only [pt,point,Joint.imageXor,linearPack,nibXor,even];bv_decide
theorem addTail (v x y : Mask) : tail2 v (x ^^^ y) = tail2 v x ^^^ tail2 v y := by
  simp only [tail2,nibXor,even];bv_decide

def reached (u : V) (v : Mask) (L : List V) (K : Word) (x : Mask) :=
  Known L (pt u x) ∧ (pt u x ≠ 0 → tail2 v x ∈ sums K)

theorem source (u : V) (v : Mask) (p : basic I) (m : x ∈ I) : reached u v [] [] x := by
  have h : nib 3 x ≠ 0 → x = unit 3 ∨ x = unit 11 ∨ x = unit 19 ∨ x = unit 27 := by
    intro b
    have y : x.getLsbD 3 ∨ x.getLsbD 11 ∨ x.getLsbD 19 ∨ x.getLsbD 27 := by
      unfold nib at b;bv_decide
    rcases y with d|d|d|d
    · exact .inl (p.2 3 (by decide) _ m d)
    · exact .inr (.inl (p.2 11 (by decide) _ m d))
    · exact .inr (.inr (.inl (p.2 19 (by decide) _ m d)))
    exact .inr (.inr (.inr (p.2 27 (by decide) _ m d)))
  have a : nib 7 x ≠ 0 → localTo 7 x := p.1 _ m _ (by decide)
  have b : nib 2 x ≠ 0 → localTo 2 x := p.1 _ m _ (by decide)
  refine ⟨.inl ?_,fun y => List.mem_singleton.mpr ?_⟩
  all_goals
    simp only [pt,point,localTo,Twelve.pack,Joint.image,stripe,even,nib,unit,tail2,free,V] at *
    bv_decide

theorem split (w : containsAll I G) (p : basic I) (u : V) (v : Mask) :
    ∃ L K, Ordered L ∧ L.length + K.length ≤ (G.filter (live u v)).length ∧
      ∀ x ∈ G.map val ++ I, reached u v L K x := by
  induction G with
  | nil => exact ⟨[],[],.nil,by simp,fun _ h => source _ _ p h⟩
  | cons g G ih =>
    obtain ⟨L,K,k,n,y⟩ := ih w.2.2
    have a := y _ w.1
    have b := y _ w.2.1
    have j : pt u (val g) = pt u g.1 ^^^ pt u g.2 := addPt _ _ _
    have t : tail2 v (val g) = tail2 v g.1 ^^^ tail2 v g.2 := addTail _ _ _
    by_cases q : Known L (pt u (val g))
    · by_cases r : pt u (val g) = 0 ∨ tail2 v (val g) ∈ sums K
      · refine ⟨L,K,k,?_,?_⟩
        · rw [List.filter_cons];split <;> first | exact n | exact Nat.le_succ_of_le n
        intro z h
        rcases List.mem_cons.mp h with rfl|l
        · exact ⟨q,fun s => r.resolve_left s⟩
        exact y _ l
      have d : live u v g := by
        apply Classical.byContradiction;intro f
        simp only [live,bill,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,not_and,
          not_or,Classical.not_not] at f
        by_cases h : pt u g.1 = 0 ∧ tail2 v g.1 = 0
        · rw [h.1,show (0:V) ^^^ pt u g.2 = pt u g.2 by bv_decide] at j
          rw [h.2,show (0:Mask) ^^^ tail2 v g.2 = tail2 v g.2 by bv_decide] at t
          exact r (.inr (t.symm ▸ b.2 (fun z => r (.inl (j.trans z)))))
        have e := f (by by_cases l : pt u g.1 = 0; exact .inr (fun z => h ⟨l,z⟩);exact .inl l)
        rw [e.1,show pt u g.1 ^^^ (0:V) = pt u g.1 by bv_decide] at j
        rw [e.2,show tail2 v g.1 ^^^ (0:Mask) = tail2 v g.1 by bv_decide] at t
        exact r (.inr (t.symm ▸ a.2 (fun z => r (.inl (j.trans z)))))
      refine ⟨L,tail2 v (val g)::K,k,?_,?_⟩
      · rw [List.filter_cons,if_pos d,List.length_cons,List.length_cons];omega
      intro z h
      rcases List.mem_cons.mp h with rfl|l
      · exact ⟨q,fun _ => memberSum List.mem_cons_self⟩
      exact ⟨(y _ l).1,fun x => Dense.appR [_] K ((y _ l).2 x)⟩
    have l : pt u g.1 ≠ 0 := by
      intro h;rw [j,h,show (0:V) ^^^ pt u g.2 = pt u g.2 by bv_decide] at q;exact q b.1
    have r : pt u g.2 ≠ 0 := by
      intro h;rw [j,h,show pt u g.1 ^^^ (0:V) = pt u g.1 by bv_decide] at q;exact q a.1
    have d : live u v g := by simp only [live,bill,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne];exact ⟨.inl l,.inl r⟩
    refine ⟨pt u (val g)::L,K,?_,?_,?_⟩
    · rw [j] at q ⊢;exact .cons k a.1 b.1 q
    · rw [List.filter_cons,if_pos d,List.length_cons,List.length_cons];omega
    intro z h
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨.inr List.mem_cons_self,fun _ => t.symm ▸ Innovations.add (a.2 l) (b.2 r)⟩
    exact ⟨(y _ m).1.imp_right (List.mem_cons_of_mem _),(y _ m).2⟩
end MC.Cut.Strip.Supply
