import FifthParents
namespace MC.Cut.Strip.Fold.Triad.Fifth
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j : Nat} {a b x y z : Mask}
open Core.Trim
theorem no035 (p : Routes.Valid F) (h : Saturated F) (l : F.length ≤ 76)
    (s : affected F ⊆ [0,3,5]) : False := by
  have c := cleanOf F (by decide : [2,6,7] ⊆ positions) s (by decide)
  obtain ⟨u,v,w⟩ := limit5 p h l c
  have no : fees F = 11 → ∀ a, ¬noise F a := by
    intro k a r
    obtain ⟨x,m,j,q,_⟩ := r
    exact q (Six.avoidsFive p (Nat.le_of_eq k) m j)
  have alt {a : Mask} := alternatives (a:=a) p c (by omega) (by omega)
  by_cases t : 3 ≤ Joint.paid F 4
  · obtain ⟨a,m,j⟩ := oneHole p (by omega)
    obtain ⟨g,r,_⟩ := (alt m j).resolve_left (no (by omega) a)
    have := List.length_pos_of_mem r;omega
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
#print axioms no035
end
end MC.Cut.Strip.Fold.Triad.Fifth
