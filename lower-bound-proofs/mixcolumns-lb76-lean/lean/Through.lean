import PairCount
namespace MC.Cut.Strip.Fold.Triad.TwoGap
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
set_option maxHeartbeats 5500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z : Mask}
namespace Shear
open Seventh
variable {e : Mask}

def imageOf (e : Mask) := Exterior.part Exterior.activeBits ∘ change e

theorem imageVal (e : Mask) (g : Gate) : val (imageOf e g) = Exterior.key (move e (val g)) := by
  unfold imageOf
  rw [Function.comp_apply,Exterior.part_val,change_val]
  rfl

theorem lowImage (he : Triple.high e = e) (g : Gate) :
    nib 0 (val (imageOf e g)) = nib 0 (val g) ∧ nib 3 (val (imageOf e g)) = nib 3 (val g) := by
  rw [imageVal]
  unfold Triple.high stripe at he
  unfold nib Exterior.key move stripe
  bv_decide

theorem through (p : Valid F) (he : Triple.high e = e) :
    ∃ G, Valid G ∧ (G.filter Triple.helper).Sublist ((F.filter Triple.helper).map (imageOf e)) := by
  obtain ⟨w,h,k⟩ := restore he p.ok outputs (List.Subset.refl _)
  let A := outputs.map (fixOut e) ++ (F.map (change e) ++ base)
  have r : Computes A := ⟨w,h⟩
  have run : containsAll (0 :: inputs) A :=
    Ripple.fromInputs r.1 (fun _ v => List.mem_cons_of_mem _ v)
  obtain ⟨H,hg,c,_,t⟩ := Core.assembleSub run (fun x m =>
    List.mem_append.mpr ((List.mem_append.mp (r.2 x m)).imp_right (fun q => List.mem_cons_of_mem _ q)))
  have q : Valid H := ⟨hg,c⟩
  have b : base.filter Triple.helper = [] := by native_decide
  have u := t.filter Triple.helper
  unfold A at u
  rw [List.filter_append,k,List.nil_append,List.filter_append,b,List.append_nil] at u
  have sub (L : List Gate) : ((L.map (change e)).filter Triple.helper).Sublist
      ((L.filter Triple.helper).map (change e)) := by
    induction L with
    | nil => exact .slnil
    | cons g L ih =>
      simp only [List.map_cons,List.filter_cons]
      by_cases a : Triple.helper (change e g)
      · rw [if_pos a,if_pos (helper_of_move he a),List.map_cons]
        exact ih.cons₂ _
      · rw [if_neg a]
        split
        · exact ih.cons _
        · exact ih
  obtain ⟨G,v,s⟩ := Exterior.prep q
  obtain ⟨a,d⟩ := Exterior.clean H
  have none (L : List Gate) (c : L.filter Exterior.charged = []) : L.filter Triple.helper = [] := by
    rw [List.filter_eq_nil_iff] at c ⊢
    intro g m
    simpa using Exterior.charges g (by simpa using c _ m)
  have m := s.filter Triple.helper
  rw [List.filter_append,none _ a,List.nil_append,List.filter_append,none _ d,List.append_nil,
    Exterior.filter_project _ (fun g => (Exterior.fresh_part g).2)] at m
  have n := m.trans ((u.trans (sub F)).map (Exterior.part Exterior.activeBits))
  rw [List.map_map] at n
  exact ⟨G,v,n⟩

theorem throughTag (he : Triple.high e = e)
    (t : (G.filter Triple.helper).Sublist ((F.filter Triple.helper).map (imageOf e)))
    (C : Nib → Nib → Bool) :
    (G.filter (tagged 0 3 C)).Sublist ((F.filter (tagged 0 3 C)).map (imageOf e)) := by
  let f (g : Gate) := C (nib 0 (val g)) (nib 3 (val g))
  have eq : f ∘ imageOf e = f := by
    funext g
    simp [f,(lowImage he g).1,(lowImage he g).2]
  have u := t.filter f
  rw [List.filter_map,eq,List.filter_filter,List.filter_filter] at u
  have ef : (fun a => f a && Triple.helper a) = tagged 0 3 C := by funext g; exact Bool.and_comm _ _
  rwa [ef] at u

def goalTag (x : Mask) :=
  ((nib 3 x == 0 && MC.Side.targets.contains (face 0 x)) ||
   (nib 0 x == 0 && MC.Side.targets.contains (face 3 x)))

theorem keyNibs (x : Mask) : nib 0 (Exterior.key x) = nib 0 x ∧ nib 3 (Exterior.key x) = nib 3 x ∧
    nib 7 (Exterior.key x) = nib 7 x := by
  unfold nib Exterior.key stripe
  bv_decide

theorem sourceIf (p : Valid F) (m : x ∈ wires F) (a : act x) (b : Exterior.key x ∉ inputs)
    (c : ¬goalTag x) : ∃ g ∈ F.filter Triple.helper, Exterior.key (val g) = Exterior.key x := by
  let P (x : Mask) := act x → Exterior.key x ∉ inputs → ¬goalTag x →
    ∃ g ∈ F.filter Triple.helper, Exterior.key (val g) = Exterior.key x
  have push (x y : Mask) (u : P x) (q : Triple.quiet y) : P (x ^^^ y) := by
    have eq : Exterior.key (x ^^^ y) = Exterior.key x := by
      simp only [Triple.quiet,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true'] at q
      unfold act Triple.high stripe at q
      unfold Exterior.key stripe
      bv_decide
    obtain ⟨w,f,g,h⟩ := quietAdd (x:=x) q
    unfold P goalTag face
    rw [w,eq,f,g,h]
    exact u
  suffices P x from this a b c
  apply ancestors (P:=P) p.ok.1 _ _ m
  · intro y v u w bad
    have test : inputs.all (fun z => decide (act z → Exterior.key z ∈ inputs)) := by native_decide
    exact (bad (of_decide_eq_true (List.all_eq_true.mp test _ v) w)).elim
  intro g v l r
  by_cases z : Triple.quiet g.2
  · exact push _ _ l z
  by_cases d : Triple.quiet g.1
  · rw [val,BitVec.xor_comm]
    exact push _ _ r d
  intro u _ bad
  have t : ¬ Triple.terminal g := fun h => bad (Bool.and_eq_true_iff.mp h).2
  have e : Triple.helper g := by simp [Triple.helper,Triple.live,Triple.feed,u,z,d,t]
  exact ⟨g,List.mem_filter.mpr ⟨v,e⟩,rfl⟩

theorem injMap {L : List Gate} {f : Gate → Mask} (nd : (L.map f).Nodup)
    (m : g ∈ L) (n : h ∈ L) (a : f g = f h) : g = h := by
  induction L with
  | nil => contradiction
  | cons z L ih =>
    rw [List.map_cons,List.nodup_cons] at nd
    rcases List.mem_cons.mp m with rfl|mg <;> rcases List.mem_cons.mp n with rfl|nh
    · rfl
    · exact (nd.1 (List.mem_map.mpr ⟨h,nh,a.symm⟩)).elim
    · exact (nd.1 (List.mem_map.mpr ⟨g,mg,a⟩)).elim
    · exact ih nd.2 mg nh

theorem tagStrict (p : Valid F) (q : Valid G) (he : Triple.high e = e)
    (t : (G.filter Triple.helper).Sublist ((F.filter Triple.helper).map (imageOf e)))
    (C : Nib → Nib → Bool)
    (mx : x ∈ wires F) (my : y ∈ wires F) (sx : act x) (sy : act y) (ox : odd x) (oy : odd y = false)
    (c : C (nib 0 x) (nib 3 x)) (eq : Exterior.key (move e x) = Exterior.key y) :
    (G.filter (tagged 0 3 C)).length < (F.filter (tagged 0 3 C)).length := by
  apply Nat.lt_of_not_ge
  intro bad
  have same := (throughTag he t C).eq_of_length_le (by simpa only [List.length_map])
  have a : residual x ≠ 0 := by
    have z : ∀ n : Nib, parity (canonical n) = false := by native_decide
    have k := z (nib 0 x ^^^ nib 3 x)
    unfold residual
    unfold odd parity at ox
    unfold parity at k
    bv_decide
  obtain ⟨g,m,u,v,w⟩ := residualSource p mx sx a
  obtain ⟨mg,hg⟩ := List.mem_filter.mp m
  have gm : g ∈ F.filter (tagged 0 3 C) :=
    List.mem_filter.mpr ⟨mg,by simp [tagged,hg,u,v,c]⟩
  have im : imageOf e g ∈ G.filter (tagged 0 3 C) := by rw [same];exact List.mem_map_of_mem gm
  have ie : val (imageOf e g) = Exterior.key y := by
    rw [imageVal,←eq]
    unfold move odd
    rw [w]
    unfold Exterior.key stripe
    unfold nib at u v w
    bv_decide
  have b : Exterior.key y ∉ inputs := by
    intro h
    have nd := (List.nodup_append.mp (wiresND q.fr)).2.2
    exact nd _ (List.mem_map_of_mem (List.mem_filter.mp im).1) _ h ie
  have gt : ¬goalTag y := by
    intro h
    have r := (Bool.and_eq_true_iff.mp (List.mem_filter.mp im).2).1
    have f := Bool.and_eq_true_iff.mp r
    have d : Triple.terminal (imageOf e g) := by
      obtain ⟨i,j,k⟩ := keyNibs y
      apply Bool.and_eq_true_iff.mpr
      refine ⟨f.1,?_⟩
      unfold face
      rw [ie,i,j,k]
      exact h
    simp [d] at f
  obtain ⟨h,n,r⟩ := sourceIf p my sy b gt
  have eqh : val (imageOf e h) = Exterior.key y := by
    rw [imageVal]
    unfold Exterior.key stripe at r ⊢
    unfold move odd parity nib
    unfold odd parity nib at oy
    bv_decide
  have low := congrArg (fun a => C (nib 0 a) (nib 3 a)) (eqh.trans ie.symm)
  simp only [(lowImage he h).1,(lowImage he h).2,(lowImage he g).1,(lowImage he g).2,u,v,c] at low
  obtain ⟨mh,hh⟩ := List.mem_filter.mp n
  have hm : h ∈ F.filter (tagged 0 3 C) :=
    List.mem_filter.mpr ⟨mh,Bool.and_eq_true_iff.mpr ⟨hh,low⟩⟩
  have nd : ((G.filter (tagged 0 3 C)).map val).Nodup :=
    List.Nodup.sublist (List.filter_sublist.map _) (List.nodup_append.mp (wiresND q.fr)).1
  rw [same,List.map_map] at nd
  obtain rfl := injMap nd gm hm (ie.trans eqh.symm)
  unfold Exterior.key stripe at r
  unfold odd parity nib at ox oy
  unfold nib at w
  bv_decide
end Shear
end
end MC.Cut.Strip.Fold.Triad.TwoGap
