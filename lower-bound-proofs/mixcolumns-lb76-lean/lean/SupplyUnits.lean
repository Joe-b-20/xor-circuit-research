import SupplyRoute
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open MC.Innovations (sums)
set_option maxHeartbeats 5000000
set_option maxRecDepth 12500
variable {G F : List Gate} {I : Word} {x y z : Mask}

def entries (g : Gate) : Word :=
  (if point g.1 = 0 then [g.1] else []) ++ (if point g.2 = 0 then [g.2] else [])
def taps (G : List Gate) := G.flatMap entries
def loss (G : List Gate) := (G.filter fun g => point (val g) == 0).length

theorem pointAdd (x y : Mask) : point (x ^^^ y) = point x ^^^ point y := by
  rw [point,Joint.imageXor,linearPack];rfl

theorem units (w : containsAll I G) (p : basic I) :
    ∃ L K, Ordered L ∧ L.length + K.length + loss G ≤ G.length ∧
      L.length + (taps G).length ≤ G.length + loss G ∧
      ∀ x ∈ G.map val ++ I, Known L (point x) ∧ (point x ≠ 0 → x &&& stripe 2 ∈ sums K) := by
  induction G with
  | nil =>
    refine ⟨[],[],.nil,by simp [loss],by simp [loss,taps],?_⟩
    intro x h
    have z := source 0 0 p h
    simpa [reached,pt,tail2] using z
  | cons g G ih =>
    obtain ⟨L,K,k,n,c,y⟩ := ih w.2.2
    have a := y _ w.1
    have b := y _ w.2.1
    have j : point (val g) = point g.1 ^^^ point g.2 := pointAdd _ _
    have t : (val g &&& stripe 2) = (g.1 &&& stripe 2) ^^^ (g.2 &&& stripe 2) := by
      unfold val;bv_decide
    have cost : (taps (g::G)).length + loss G ≤ (taps G).length + 1 + loss (g::G) := by
      simp only [taps,List.flatMap_cons,List.length_append,entries,loss,List.filter_cons,beq_iff_eq]
      split <;> split <;> split <;> simp only [List.length_cons,List.length_nil] <;>
        first | omega | (exfalso; revert j;bv_decide)
    by_cases q : Known L (point (val g))
    · by_cases r : point (val g) = 0 ∨ val g &&& stripe 2 ∈ sums K
      · refine ⟨L,K,k,?_,by rw [List.length_cons];omega,?_⟩
        · unfold loss at *
          rw [List.filter_cons,List.length_cons];split <;> first | omega | (rw [List.length_cons];omega)
        intro z h
        rcases List.mem_cons.mp h with rfl|l
        · exact ⟨q,fun s => r.resolve_left s⟩
        exact y _ l
      have f : point (val g) ≠ 0 := fun z => r (.inl z)
      have d : loss (g::G) = loss G := by simp only [loss,List.filter_cons,beq_iff_eq,if_neg f]
      refine ⟨L,(val g &&& stripe 2)::K,k,by rw [d,List.length_cons,List.length_cons];omega,
        by rw [List.length_cons];omega,?_⟩
      intro z h
      rcases List.mem_cons.mp h with rfl|l
      · exact ⟨q,fun _ => memberSum List.mem_cons_self⟩
      exact ⟨(y _ l).1,fun x => Dense.appR [_] K ((y _ l).2 x)⟩
    have l : point g.1 ≠ 0 := by
      intro h;rw [j,h,show (0:V) ^^^ point g.2 = point g.2 by bv_decide] at q;exact q b.1
    have r : point g.2 ≠ 0 := by
      intro h;rw [j,h,show point g.1 ^^^ (0:V) = point g.1 by bv_decide] at q;exact q a.1
    have f : point (val g) ≠ 0 := by intro e;apply q;rw [e];exact .inl (by decide)
    have d : loss (g::G) = loss G := by simp only [loss,List.filter_cons,beq_iff_eq,if_neg f]
    have e : taps (g::G) = taps G := by
      simp only [taps,List.flatMap_cons,entries,if_neg l,if_neg r,List.nil_append]
    refine ⟨point (val g)::L,K,?_,by rw [d,List.length_cons,List.length_cons];omega,
      by rw [d,e,List.length_cons,List.length_cons];omega,?_⟩
    · rw [j] at q ⊢;exact .cons k a.1 b.1 q
    intro z h
    rcases List.mem_cons.mp h with rfl|m
    · exact ⟨.inr List.mem_cons_self,fun _ => t.symm ▸ Innovations.add (a.2 l) (b.2 r)⟩
    exact ⟨(y _ m).1.imp_right (List.mem_cons_of_mem _),(y _ m).2⟩

theorem three (w : containsAll I G) (r : ready I G) (p : basic I) (n : G.length ≤ 15) :
    (taps G).length ≤ 3 := by
  obtain ⟨s,x,h,y,i,z,j,k⟩ := r
  obtain ⟨L,K,d,m,c,q⟩ := units w p
  have goals : Right.got L := by
    intro t w
    rw [←needed.2.2.1] at w
    obtain ⟨e,o,rfl⟩ := List.mem_map.mp w
    exact (q _ (s o)).1
  have low := Right.directCount d goals (q _ h).1 (q _ i).1 (q _ j).1 k.1
  have hi := rankOf (K:=K) needed.2.2.2 (by
    intro a m
    have b := List.mem_of_mem_take m
    exact (q _ (s b)).2 (bne_iff_ne.mp (List.all_eq_true.mp needed.2.1 _ b)))
  change 3 ≤ K.length at hi
  omega
end MC.Cut.Strip.Supply
