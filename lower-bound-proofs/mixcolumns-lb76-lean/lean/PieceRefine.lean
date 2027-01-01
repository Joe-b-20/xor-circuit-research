import PieceColors
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 4100000
set_option maxRecDepth 7000
variable {S : Tests} {D : Test} {G : Program} {g : Gate}

theorem grow (v : Colors G D S) (a : Additive D)
    (x : g.1 ∈ wires G) (y : g.2 ∈ wires G) :
    ∃ R, Colors (g::G) D R := by
  have j := v.cover _ x
  have k := v.cover _ y
  have n := v.charge
  have value : cost (g::G) D = cost G D + (D g.1 && D g.2).toNat := by
    unfold cost
    rw [List.filter_cons];split <;> simp_all only [Bool.toNat_true,Bool.toNat_false,List.length_cons,
      Bool.not_eq_true, Nat.add_zero]
  cases e : D g.1 && D g.2
  · refine ⟨S,v.soundness,?_,by rw [value,e];simp;exact n⟩
    intro u m
    rcases List.mem_cons.mp m with rfl|i
    · exact onValue a (fun _ h => (v.soundness _ h).1) j k e
    exact v.cover _ i
  obtain ⟨b,c⟩ := Bool.and_eq_true_iff.mp e
  rw [b,Bool.toNat_true] at j
  rw [c,Bool.toNat_true] at k
  let P := S.filter (touches g)
  let Q := S.filter fun f => !touches g f
  have d : ∀ f ∈ Q, sound f := fun _ m => v.soundness _ (List.mem_filter.mp m).1
  have h := unionPlus (S := P) (fun _ m => (v.soundness _ (List.mem_filter.mp m).1).1)
  have r (w : Mask) : markedAt S w = markedAt P w + markedAt Q w := cutTests S g w
  have z : markedAt Q g.1 = 0 ∧ markedAt Q g.2 = 0 := touched S g
  have i : unionTest P g.1 = true := by
    have := r g.1
    unfold unionTest;exact decide_eq_true (by omega)
  have l : unionTest P g.2 = true := by
    have := r g.2
    unfold unionTest;exact decide_eq_true (by omega)
  refine ⟨unionTest P::Q,?_,?_,?_⟩
  · intro f m
    rcases List.mem_cons.mp m with rfl|m
    · exact ⟨h,_,i⟩
    exact d _ m
  · intro w m
    rw [addMark]
    rcases List.mem_cons.mp m with rfl|m
    · have f := onValue (g := g) (D := fun _ => false) (S := Q) (by intro;intro;rfl)
        (fun _ m => (d _ m).1) z.1 z.2 rfl
      rw [f,val,h,i,l,a,b,c];rfl
    have p := v.cover _ m
    have u := r w
    unfold unionTest
    cases z' : D w <;> simp only [z',Bool.toNat_true,Bool.toNat_false] at p ⊢
    all_goals by_cases k : markedAt P w % 2 = 1 <;> simp [k] <;> omega
  · have f : P.length ≤ 2 := Nat.le_trans (unionSize S g) (by omega)
    have o : P.length+Q.length = S.length := by
      simpa [P,Q] using (List.filter_append_perm (touches g) S).length_eq
    rw [value,e,Bool.toNat_true,List.length_cons];omega

def probe (i : Nat) : Test := fun x => x.getLsbD i

theorem initial (D : Test) : ∃ S, Colors [] D S := by
  let ids := List.range 32
  let J := ids.filter fun i => D (unit i)
  have unitOK : ids.all fun i => (unit i).getLsbD i &&
      ids.all fun j => ((unit i).getLsbD j == (i == j)) := by native_decide
  refine ⟨J.map probe,?_,?_,?_⟩
  · intro f m
    obtain ⟨i,u,rfl⟩ := List.mem_map.mp m
    refine ⟨fun x y => BitVec.getLsbD_xor,unit i,?_⟩
    exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp unitOK _ (List.mem_filter.mp u).1)).1
  · intro x m
    have r : x ∈ inputs := m
    obtain ⟨i,l,rfl⟩ := List.mem_map.mp r
    have g := (Bool.and_eq_true_iff.mp (List.all_eq_true.mp unitOK _ l)).2
    have e : (J.map probe).filter (fun f => f (unit i)) =
        (J.filter fun j => j == i).map probe := by
      rw [List.filter_map]
      apply congrArg (List.map probe)
      apply List.filter_congr
      intro j c
      change (unit i).getLsbD j = _
      rw [beq_iff_eq.mp (List.all_eq_true.mp g _ (List.mem_filter.mp c).1)];apply Bool.eq_iff_iff.mpr;simp only [beq_iff_eq];exact eq_comm
    have nd : J.Nodup := List.nodup_range.filter _
    rw [markedAt,e,List.length_map,← List.count_eq_length_filter,nd.count]
    cases a : D (unit i) <;> simp [J,ids,l,a]
  · rw [inputs,List.filter_map,List.length_map,List.length_map]
    exact Nat.le_add_left _ _

theorem refineTest (w : wellFormed G) (a : Additive D) : ∃ S, Colors G D S := by
  induction G with
  | nil => exact initial D
  | cons g G ih =>
    obtain ⟨⟨x,y⟩,w⟩ := wf_cons.mp w
    obtain ⟨S,v⟩ := ih w
    exact grow v a x y

#print axioms MC.Pieces.refineTest
end MC.Pieces
