import Complete94
import HeadCore
namespace MC.Head
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open MC.Cut MC.Cut.Strip
open Joint
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
variable {F : Bundle.Plan} {G : List Gate} {J : Word} {x : Mask} {i : Nat}

/-- Rotate both nibbles together, preserving all eight input directions. -/
private def rotate (v : Val) : Val :=
  ((v &&& 119) <<< 1) ||| ((v &&& 136) >>> 3)

private def roll : Nat → Val → Val
  | 0, v => v
  | n+1, v => rotate (roll n v)

private def byte (i : Nat) (x : Mask) : Val := roll i (nib 7 x ++ nib 0 x)

private theorem rollXor (i : Nat) (a b : Val) :
    roll i (a ^^^ b) = roll i a ^^^ roll i b := by
  induction i with
  | zero => rfl
  | succ n ih =>
    rw [roll,ih,roll,roll]
    have h : ∀ v w : Val, rotate (v ^^^ w) = rotate v ^^^ rotate w := by
      intro v w
      unfold rotate
      unfold Val at *
      bv_decide
    exact h _ _

private theorem byteVal (i : Nat) (g : Gate) :
    byte i (val g) = byte i g.1 ^^^ byte i g.2 := by
  unfold byte val
  rw [nibXor,nibXor,← BitVec.xor_append,rollXor]

private def basis : List Val := [0,1,2,4,8,16,32,64,128]

private theorem baseProjection : ∀ i ∈ List.range 4, (0 :: inputs).map (byte i) ⊆ basis := by
  native_decide

private theorem targetFacts : ∀ D ∈ reps, (D ++ fixed).length = 7 ∧
    (D ++ fixed).Nodup ∧ (∀ t ∈ D ++ fixed, t ∉ basis) := by native_decide

private theorem covers : (subsets both).all (fun Y => !spans Y || (List.range 4).any fun i =>
    reps.any fun D => (D ++ fixed).all (fun v =>
      (Y ++ goals).any fun x => byte i x == v)) := by native_decide

private theorem select (out : goals ⊆ J) (b : spans (diagIn J)) :
    ∃ i ∈ List.range 4, ∃ D ∈ reps, D ++ fixed ⊆ J.map (byte i) := by
  have e := List.all_eq_true.mp covers (diagIn J) (containsFilter _ _)
  rw [b,Bool.not_true,Bool.false_or] at e
  obtain ⟨i,r,u⟩ := List.any_eq_true.mp e
  obtain ⟨D,m,v⟩ := List.any_eq_true.mp u
  refine ⟨i,r,D,m,?_⟩
  intro y s
  obtain ⟨x,a,c⟩ := List.any_eq_true.mp (List.all_eq_true.mp v y s)
  have l : x ∈ J := (List.mem_append.mp a).elim
    (fun t => List.contains_iff_mem.mp (List.mem_filter.mp t).2) (fun t => out t)
  exact List.mem_map.mpr ⟨x,l,beq_iff_eq.mp c⟩

private def retained (g : Gate) := val g &&& stripe 0 != 0 || val g &&& stripe 7 != 0

private theorem unused {g : Gate} (h : retained g ≠ true) (i : Nat) :
    byte i (val g) = 0 := by
  have z : nib 7 (val g) ++ nib 0 (val g) = (0 : Val) := by
    unfold retained at h
    generalize val g = v at *
    unfold nib stripe at *
    bv_decide
  rw [byte,z]
  induction i with
  | zero => rfl
  | succ n ih => rw [roll,ih]; rfl

/-- The initial gates on stripe 7 disappear when that stripe is unpaid.
All retained gates are therefore covered by the head toll and the ten
gates of its basic allowance. -/
private theorem cap (p : Bundle.Valid F) (z : Joint.paid F.root 7 = 0) :
    ((Bundle.headRun F).filter retained).length ≤ 10 + Bundle.toll F 0 := by
  have h : (Bundle.base F).filter retained =
      F.root.filter (Joint.used (stage F.root) 0) := by
    rw [Bundle.base,List.filter_filter]
    apply List.filter_congr
    intro g m
    by_cases t : val g ∈ stage F.root
    · have n : val g &&& stripe 7 = 0 := by
        apply Classical.byContradiction
        intro u
        have mem : g ∈ F.root.filter (Joint.used (stage F.root) 7) :=
          List.mem_filter.mpr ⟨m,by simp [Joint.used,t]; exact u⟩
        exact (Nat.ne_of_gt (List.length_pos_of_mem mem)) z
      simp [retained,Joint.used,t,n]
    simp [Joint.used,t]
  have b : ((Bundle.headRun F).filter retained).length ≤
      Joint.paid F.root 0 + Bundle.size F 0 := by
    change ((F.run 0 ++ ((1,1)::Bundle.base F)).filter retained).length ≤ _ + _
    rw [List.filter_append,List.filter_cons,if_neg (by decide : retained (1,1) ≠ true),
      h,List.length_append]
    have := List.length_filter_le retained (F.run 0)
    unfold Joint.paid Bundle.size
    omega
  have l := pricePaid p.fr (i:=0) (by decide)
  rw [Bundle.toll,Joint.margin,Bundle.delta,show billAt 0 = 14 by decide]
  rw [Joint.fee,if_neg (by decide),if_pos (by decide),(budgets _).2.2.1,Nat.add_zero] at l ⊢
  rw [feeAt,if_neg (by decide),if_neg (by decide),show prev 0 = 7 by decide]
  omega

private theorem projected (w : wellFormed G) (s : i ∈ List.range 4) (P : Val → Prop)
    (base : ∀ t ∈ basis, P t)
    (step : ∀ g ∈ G.filter retained, P (byte i g.1) → P (byte i g.2) → P (byte i (val g))) :
    ∀ t ∈ (wires G).map (byte i), P t := by
  intro t mt
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp mt
  apply ancestors (P := fun y => P (byte i y)) w _ _ m
  · intro y my _
    exact base _ (baseProjection i s (List.mem_map.mpr ⟨y,List.mem_cons_of_mem _ my,rfl⟩))
  · intro g mg a b
    by_cases z : retained g = true
    · exact step g (List.mem_filter.mpr ⟨mg,z⟩) a b
    rw [unused z]
    exact base _ (by decide)

private theorem splitCount (T L : List Val) :
    (L.filter (fun v => decide (v ∈ T))).length +
    (L.filter (fun v => decide (v ∉ T))).length = L.length := by
  induction L with
  | nil => rfl
  | cons v vs ih =>
    by_cases m : v ∈ T <;> simp [m] at ih ⊢ <;> omega

theorem shortHead (p : Bundle.Valid F) (d : Bundle.delta F 1 = 0)
    (z : Joint.paid F.root 7 = 0) (b : Bundle.toll F 0 ≤ 2) :
    ∃ D ∈ reps, ∃ H : List Val, H.length ≤ 5 ∧
      ∀ t ∈ D ++ fixed, Reach (D ++ fixed) H t := by
  obtain ⟨w,_,o⟩ := Bundle.headOK p
  obtain ⟨i,s,D,m,out⟩ := select o (Bundle.hasBasis p d)
  let T := D ++ fixed
  let moves := ((Bundle.headRun F).filter retained).map (fun g => byte i (val g))
  let H := moves.filter (fun v => decide (v ∉ T))
  refine ⟨D,m,H,?_,?_⟩
  · obtain ⟨len,nd,disj⟩ := targetFacts D m
    have h := projected w s (fun t => t ∈ basis ∨ t ∈ moves)
      (fun _ mt => .inl mt) (fun g mg _ _ => .inr (List.mem_map.mpr ⟨g,mg,rfl⟩))
    have incl : D ++ fixed ⊆ moves.filter (fun v => decide (v ∈ T)) := by
      intro t mt
      exact List.mem_filter.mpr ⟨(h t (out mt)).resolve_left (disj t mt),decide_eq_true mt⟩
    have lb := subLen nd (fun _ mt => incl mt)
    have eq := splitCount T moves
    have eq' : moves.length = ((Bundle.headRun F).filter retained).length := List.length_map _
    have lim := cap p z
    unfold H
    omega
  · intro t mt
    apply projected w s (Reach T H) _ _ t (out mt)
    · exact fun _ mb => .base mb
    intro g mg a c
    rw [byteVal]
    apply Reach.step a c
    rw [←byteVal]
    by_cases u : byte i (val g) ∈ T
    · exact .inl u
    exact .inr (List.mem_filter.mpr ⟨List.mem_map.mpr ⟨g,mg,rfl⟩,decide_eq_true u⟩)

end MC.Head
