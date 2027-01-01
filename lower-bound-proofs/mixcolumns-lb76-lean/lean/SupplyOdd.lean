import SupplyRank
namespace MC.Cut.Strip.Supply
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports Twelve
open MC.Innovations (sums)
set_option maxHeartbeats 6000000
set_option maxRecDepth 13000
variable {G F : List Gate} {I : Word} {x y z : Mask}

def clearAt (x : Mask) := even (nib 7 x) && even (nib 2 x)
theorem clearValid (k : valid x) : clearAt x := by
  rw [clearAt,k.1,k.2];rfl
theorem needed : (primary (col 3)).all clearAt ∧
    (primary (col 3)).all (fun x => point x != 0) ∧
    (primary (col 3)).map point = Twelve.fixed ∧
    IndependentAt (stripe 2) ((primary (col 3)).take 3) := by
  unfold IndependentAt
  native_decide

theorem same (u : V) (v : Mask) (k : clearAt x) :
    pt u x = point x ∧ tail2 v x = x &&& stripe 2 := by
  obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp k
  rw [pt,if_pos l,tail2,if_pos r];bv_decide

theorem rank15 (w : containsAll I G) (r : ready I G) (p : basic I) (u : V) (v : Mask) :
    15 ≤ (G.filter (live u v)).length := by
  obtain ⟨s,x,h,y,i,z,j,k⟩ := r
  obtain ⟨L,K,d,n,q⟩ := split w p u v
  have got (x) (a : x ∈ G.map val ++ I) (b : clearAt x) : Known L (point x) := by
    rw [←(same u v b).1];exact (q _ a).1
  have goals : Right.got L := by
    intro t m
    rw [←needed.2.2.1] at m
    obtain ⟨e,o,rfl⟩ := List.mem_map.mp m
    exact got _ (s o) (List.all_eq_true.mp needed.1 _ o)
  have low := Right.directCount d goals (got _ h (clearValid k.2.1))
    (got _ i (clearValid k.2.2.1)) (got _ j (clearValid k.2.2.2)) k.1
  have hi := rankOf (K:=K) needed.2.2.2 (by
    intro a m
    have b := List.mem_of_mem_take m
    obtain ⟨e1,e2⟩ := same u v (List.all_eq_true.mp needed.1 a b)
    rw [←e2]
    exact (q _ (s b)).2 (by rw [e1];exact bne_iff_ne.mp (List.all_eq_true.mp needed.2.1 _ b)))
  change 3 ≤ K.length at hi
  omega

theorem everyLive (w : containsAll I G) (r : ready I G) (p : basic I) (n : G.length ≤ 15)
    (u : V) (v : Mask) : ∀ g ∈ G, live u v g := by
  have b := rank15 w r p u v
  have all : G.filter (live u v) = G := List.Sublist.eq_of_length ((List.filter_sublist))
    (Nat.le_antisymm (List.length_filter_le _ _) (by omega))
  intro g m
  exact (List.mem_filter.mp (show g ∈ G.filter (live u v) by rw [all];exact m)).2

theorem killed (p : basic I) (m : x ∈ I) (v : ¬ clearAt x) :
    ¬ bill (point x) (x &&& stripe 2) x := by
  have a : nib 7 x ≠ 0 → localTo 7 x := p.1 _ m _ (by decide)
  have b : nib 2 x ≠ 0 → localTo 2 x := p.1 _ m _ (by decide)
  simp only [pt,point,bill,clearAt,localTo,Twelve.pack,Joint.image,stripe,even,nib,tail2,V] at *
  bv_decide

theorem pureRun (w : containsAll I G) (r : ready I G) (p : basic I) (n : G.length ≤ 15) :
    containsAll (I.filter clearAt) G ∧ ready (I.filter clearAt) G := by
  have use (x) (m : x ∈ I) (g : Gate) (j : g ∈ G) (v : x = g.1 ∨ x = g.2) : clearAt x := by
    apply Classical.byContradiction
    intro t
    have a := Bool.and_eq_true_iff.mp (everyLive w r p n (point x) (x &&& stripe 2) g j)
    exact killed p m t (by rcases v with rfl|rfl;exact a.1;exact a.2)
  have inc (x) (a : x ∈ G.map val ++ I) (b : clearAt x) :
      x ∈ G.map val ++ I.filter clearAt :=
    List.mem_append.mpr ((List.mem_append.mp a).imp_right fun m => List.mem_filter.mpr ⟨m,b⟩)
  constructor
  · suffices ∀ F : List Gate, F ⊆ G → containsAll I F → containsAll (I.filter clearAt) F from
      this _ (List.Subset.refl _) w
    intro F
    induction F with
    | nil => exact fun _ _ => True.intro
    | cons g F ih =>
      intro s k
      obtain ⟨a,b⟩ := List.cons_subset.mp s
      refine ⟨List.mem_append.mpr ((List.mem_append.mp k.1).imp_right fun m => ?_),
        List.mem_append.mpr ((List.mem_append.mp k.2.1).imp_right fun m => ?_),ih b k.2.2⟩
      · exact List.mem_filter.mpr ⟨m,use _ m _ a (.inl rfl)⟩
      exact List.mem_filter.mpr ⟨m,use _ m _ a (.inr rfl)⟩
  obtain ⟨s,x,h,y,i,z,j,k⟩ := r
  exact ⟨fun _ m => inc _ (s m) (List.all_eq_true.mp needed.1 _ m),
      x,inc _ h (clearValid k.2.1),y,inc _ i (clearValid k.2.2.1),z,inc _ j (clearValid k.2.2.2),k⟩

theorem limited {J : Word} {d : Dict} {j : Nat} (k : Right.narrow d)
    (sub : ∀ x ∈ J, inside (nib j x) d) : small J j := by
  have eq : book j J ||| d = d := by
    induction J with
    | nil => simp [book]
    | cons a J ih =>
      obtain ⟨l,r⟩ := List.forall_mem_cons.mp sub
      change flag (nib j a) ||| book j J ||| d = d
      rw [BitVec.or_assoc,ih r];exact l
  have s : (Right.evenList.filter (fun x => decide (inside x (book j J)))) ⊆
      (Right.evenList.filter (fun x => decide (inside x d))) := by
    intro x m
    obtain ⟨u,v⟩ := List.mem_filter.mp m
    have q := of_decide_eq_true v
    exact List.mem_filter.mpr ⟨u,decide_eq_true (by
      unfold inside at *;rw [←eq,←BitVec.or_assoc,q])⟩
  exact Nat.le_trans (subLen ((show Right.evenList.Nodup by decide).filter _) s) k

/-- Raw odd inputs and other odd single-position signals are allowed in any number. -/
theorem barrier (w : containsAll I G) (r : ready I G) (p : basic I)
    (hi : small I 7) (lo : small I 2) : 16 ≤ G.length := by
  apply Nat.le_of_not_gt; intro n
  obtain ⟨a,b⟩ := pureRun w r p (by omega)
  have s (x) (m : x ∈ I.filter clearAt) := List.mem_filter.mp m
  have q : basic (I.filter clearAt) :=
    ⟨fun _ m => p.1 _ (s _ m).1,fun i t _ m => p.2 i t _ (s _ m).1⟩
  have v (j) (u : small I j) : small (I.filter clearAt) j :=
    limited u (fun _ m => booked j (s _ m).1)
  have y := sixteen a b q (v _ hi) (v _ lo) (fun _ m => (Bool.and_eq_true_iff.mp (s _ m).2).1)
    (fun _ m => (Bool.and_eq_true_iff.mp (s _ m).2).2)
  omega
#print axioms barrier
end MC.Cut.Strip.Supply
