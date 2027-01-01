import SupplyExtract
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open Joint Right
set_option maxHeartbeats 8000000
set_option maxRecDepth 15000
variable {G Q : List Gate} {I J S : Word} {B : Board} {x y z : Mask} {d : Nat}

theorem simpleOf (x : Mask) (u : residue 4 x = 0) : simple x := by
  simp only [simple,valid,point,nib,even,Joint.image,stripe,Twelve.pack,Twelve.diag,V,
    residue,diagWord,prev] at *
  bv_decide

theorem purchase (w : containsAll J Q) (out : primary (col 4) ⊆ Q.map val ++ J)
    (a : ∀ x ∈ I, Pure x) (s : Permits I J 4) (z : (0:Mask) ∈ S)
    (b : ∀ x ∈ J, nib 4 x = 0 → x ∈ S)
    (v : L Kind.first (book 4 I) + Q.length ≤ 10+d)
    (m : d = 0 ∨ d = 1 ∧ book 4 I ∈ Back.nearSet) : canPay S d := by
  obtain ⟨C,D,h,n,u⟩ := factor w out
  rw [show (col 4).length = 4 by rfl] at u
  have t : ∀ x ∈ primary C, nib 4 x ≠ 0 → localTo 4 x ∧ x ∈ I := by
    intro x p l
    rcases s _ (h.src p) with e|e
    · exact ⟨a _ e _ (by decide) l,e⟩
    rw [(freeAt (j:=4) (.inr rfl)).2.1] at e
    exact (l (vanish (by decide) e)).elim
  have eq : mat (tile 4 4 C) = sameBit := by
    rw [see,← (facts 4 (by decide)).1]
    unfold view;rw [h.mat,h.mat,h.mat,h.mat]
  let r := book 4 (D.map val ++ side (col 4))
  have cv : cover (book 4 I) r (tile 4 4 C) := by
    intro x m
    obtain ⟨p,l,rfl⟩ := List.mem_map.mp m
    obtain ⟨l,e⟩ := List.mem_filter.mp l
    exact ⟨booked 4 (t _ (List.mem_map_of_mem (f:=Prod.fst) l) (bne_iff_ne.mp e)).2,
      booked 4 (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  have nd := tileND (j:=4) (by decide) n (fun _ p l => (t _ p l).1)
  have c : cost r ≤ D.length := by
    have y := charges h.run 4
    rw [(facts 4 (by decide)).2.2.2.1,Nat.add_zero] at y;exact y
  have k : (tile 4 4 C).length + (terms C).length = C.length := by
    simpa only [ext,terms,List.length_map] using splitSize 4 point C
  have p0 : (terms C).length ≤ 4 ∧ (d ≠ 0 → (terms C).length = 4 → narrow r) := by
    rcases m with y|⟨y,p⟩
    · have a1 := sound (verified Kind.first) (growing Kind.first) eq (nonzero _ _ _) nd cv
      have a2 := (budgets r).2.2.2.1
      simp only [price,due] at a1
      exact ⟨by omega,fun r => (r y).elim⟩
    obtain ⟨l,f⟩ := priceA p eq (nonzero _ _ _) nd cv
    exact ⟨by omega,fun _ h => f (by omega)⟩
  have rows : Supply.hit (terms C) := by
    intro i m
    rw [rows4 i m (fun _ p l => (t _ p l).1),sameRows h.mat]
  refine enough rows p0.1 (r:=r) ?_ ?_ p0.2
  · intro x l
    rcases List.mem_cons.mp l with rfl|l
    · exact ⟨z,by change inside 0 r;rw [inside,show flag 0 = 0 by decide];simp⟩
    obtain ⟨p,f,rfl⟩ := List.mem_map.mp l
    obtain ⟨l,e⟩ := List.mem_filter.mp f
    exact ⟨b _ (h.src (List.mem_map_of_mem (f:=Prod.fst) l)) (beq_iff_eq.mp e),
      booked 4 (h.out (List.mem_map_of_mem (f:=Prod.snd) l))⟩
  intro a0 x l
  obtain ⟨W,y,j⟩ := Joint.eliminate (j:=4) (.inr rfl) a s h
  have e : W = [] := List.eq_nil_of_length_eq_zero (by omega)
  rcases List.mem_cons.mp l with rfl|l
  · exact simpleOf _ (by decide)
  obtain ⟨p,f,rfl⟩ := List.mem_map.mp l
  have t := y _ (List.mem_map_of_mem (f:=Prod.fst) (List.mem_filter.mp f).1)
  exact simpleOf _ (by simpa [e,Innovations.sums] using t)

theorem joint (w : containsAll I G) (o : primary (col 3) ⊆ G.map val ++ I)
    (p : basic I) (hi : small I 7) (lo : small I 2) (k : canPay (G.map val ++ I) d) :
    16 ≤ G.length + d := by
  rcases k with h|⟨m,x,a,y,b,u⟩
  · exact Nat.le_add_right_of_le (barrier w ⟨o,h⟩ p hi lo)
  have z : containsAll I ((x,y)::G) := ⟨a,b,w⟩
  have t := barrier z ⟨fun _ m => List.mem_cons_of_mem _ (o m),u⟩ p hi lo
  rw [List.length_cons] at t;omega
end MC.Cut.Strip.Supply
