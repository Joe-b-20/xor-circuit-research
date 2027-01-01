import TrailPrice
namespace MC.Cut.Strip.Trail
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
noncomputable section
open Classical
variable {F G S A B : List Gate} {g h k : Gate} {i j t r : Nat} {x y : Mask}

variable {c : Point} {a b d : Spot}

theorem Good.skipped (q : Good F c) (u : Sends F c.t (tip c) b) :
    b ∈ laterLoss F c := by
  have saved := u
  obtain ⟨m,y,d,p,w⟩ := u
  have n := nonstage q.mark.2.1
  have z : image c b.1 (val c.v) = 0 := by
    change place F (val c.v) b.1 = c.i at w
    have e := placedView (val c.v) n b.1;rw [w] at e
    have k := blockPlace F (val c.v) b.1;rw [w] at k
    have h : (rest b.1 (val c.v)).getLsbD c.t := restBit.mpr ⟨d,q.mark.2.2.2⟩
    rw [image,Flow.shift,if_pos h,offset,if_pos k.symm,key,e]
    simp
  have l : b.2 ∈ back F c b.1 := by
    rw [q.decomp b.1] at m
    exact (List.mem_append.mp m).resolve_right (fun r => q.tipEnds ⟨b,r,saved⟩)
  refine List.mem_filter.mpr ⟨slot m y,decide_eq_true ⟨l,?_⟩⟩
  change Child c.v b.2 at p
  rcases p with e|e <;> rw [e] at z <;> simp [needed,z]

theorem Good.children (q : Good F c) (L : List Spot) (n : L.Nodup)
    (u : ∀ b ∈ L, Sends F c.t (tip c) b) : 89 + L.length ≤ routedCost F := by
  have z := subLen n (ys:=laterLoss F c) (fun _ m => q.skipped (u _ m))
  have := q.bound;omega

theorem forkPrice (p : Valid F) (f : ForkAt F t a) : 91 ≤ routedCost F := by
  obtain ⟨c,q,⟨_,b,d,u,v,n⟩,_⟩ := firstFork p (i:=a.1) (g:=a.2) f
  exact q.children [b,d] (by simp [n]) (by
    intro x m
    rcases List.mem_cons.mp m with rfl|m
    · exact u
    rcases List.mem_singleton.mp m with rfl
    exact v)

def NoFork (F : List Gate) :=
  ∀ t a b d, Mark F t a → Sends F t a b → Sends F t a d → b = d

theorem noFork (p : Valid F) (l : routedCost F ≤ 90) : NoFork F := by
  intro t a b d e u v
  apply Classical.byContradiction;intro n
  have := forkPrice p (a:=a) (t:=t) ⟨e,b,d,u,v,n⟩
  omega

theorem everyCut (p : Valid F) (l : routedCost F ≤ 90) (e : Mark F t a) :
    ∃ c, Good F c ∧ tip c = a ∧ c.t = t := by
  obtain ⟨A,B,y⟩ := List.append_of_mem e.1
  refine ⟨⟨t,a.1,a.2,B,A⟩,⟨p,y,e,?_⟩,rfl,rfl⟩
  intro v _ _ f
  have := forkPrice p f;omega

end
end MC.Cut.Strip.Trail
