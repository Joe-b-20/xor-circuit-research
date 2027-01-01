import GateRoot

namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical LastPressure Physical Triple
open Seventh TwoGap
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g : Gate} {x y z : Mask}

def charged (g : Gate) := !Triple.quiet (val g) && !Seventh.incoming g

theorem split_charge (F : List Gate) :
    (F.filter charged).length =
      (F.filter Triple.live).length + (F.filter Seventh.highOnly).length := by
  induction F with
  | nil => simp
  | cons g G ih =>
    have n : act (val g) → Triple.quiet (val g) = false := fun e => by simp [Triple.quiet,e]
    rw [List.filter_cons,List.filter_cons,List.filter_cons]
    simp only [charged,Seventh.highOnly,Code.mix,litQuiet,Triple.live,Triple.feed,Seventh.incoming]
    grind only [List.length_cons]

def part (t : Mask) (g : Gate) : Gate := (g.1 &&& t,g.2 &&& t)
theorem part_val (t : Mask) (g : Gate) : val (part t g) = val g &&& t := by
  unfold part val
  bv_decide

def wires0 (F : List Gate) := F.map val ++ (0 :: inputs)

theorem run (t : Mask) (h : inputs.all (fun x => decide (x &&& t ∈ (0 :: inputs))))
    (w : wellFormed F) :
    containsAll (0 :: inputs) (F.map (part t)) ∧ ∀ x ∈ wires F, x &&& t ∈ wires0 (F.map (part t)) := by
  induction F with
  | nil => exact ⟨trivial,fun _ m => of_decide_eq_true (List.all_eq_true.mp h _ m)⟩
  | cons g F ih =>
    obtain ⟨⟨a,b⟩,u⟩ := wf_cons.mp w
    obtain ⟨c,f⟩ := ih u
    refine ⟨⟨f _ a,f _ b,c⟩,?_⟩
    intro x m
    simp only [wires,List.map_cons,List.cons_append,List.mem_cons] at m
    simp only [wires0,List.map_cons,List.cons_append,List.mem_cons,part_val]
    exact m.imp (fun l => congrArg (fun x => x &&& t) l) (f _)

theorem splice (a : containsAll (0 :: inputs) F) (b : containsAll (0 :: inputs) G) :
    containsAll (0 :: inputs) (F ++ G) := by
  induction F with
  | nil => exact b
  | cons g F ih =>
    have sub : wires0 F ⊆ wires0 (F ++ G) := by
      simp only [wires0,List.map_append,List.append_assoc]
      intro x m
      exact List.mem_append.mpr ((List.mem_append.mp m).imp_right (fun h => List.mem_append.mpr (.inr h)))
    exact ⟨sub a.1,sub a.2.1,ih a.2.2⟩

def activeBits : Mask := stripe 0 ||| stripe 3 ||| stripe 7
def finish (x : Mask) : Gate := (key x, x &&& ~~~activeBits)
theorem done_val (x : Mask) : val (finish x) = x := by
  unfold finish val key activeBits
  bv_decide

theorem prep (p : Valid F) :
    ∃ G, Valid G ∧ G.Sublist (outputs.map finish ++ (F.map (part activeBits) ++ F.map (part (~~~activeBits)))) := by
  obtain ⟨a,b⟩ := run activeBits (by native_decide) p.ok.1
  obtain ⟨c,d⟩ := run (~~~activeBits) (by native_decide) p.ok.1
  let U := F.map (part activeBits) ++ F.map (part (~~~activeBits))
  have f (L : List Mask) (s : L ⊆ outputs) : containsAll (0 :: inputs) (L.map finish ++ U) := by
    induction L with
    | nil => change containsAll (0 :: inputs) U; unfold U; exact splice a c
    | cons x L ih =>
      obtain ⟨h,t⟩ := List.cons_subset.mp s
      have m := p.ok.2 _ h
      have p1 := b _ m
      have p2 := d _ m
      have incl (x : Mask) (v : x ∈ wires0 (F.map (part activeBits)) ∨
          x ∈ wires0 (F.map (part (~~~activeBits)))) : x ∈ wires0 (L.map finish ++ U) := by
        simp only [wires0,U,List.map_append,List.mem_append] at v ⊢
        grind only
      exact ⟨incl _ (.inl p1),incl _ (.inr p2),ih t⟩
  have o : outputs ⊆ wires0 (outputs.map finish ++ U) := by
    intro x h
    apply List.mem_append.mpr
    apply Or.inl
    exact List.mem_map.mpr ⟨finish x,List.mem_append.mpr (.inl (List.mem_map_of_mem h)),done_val x⟩
  obtain ⟨G,w,r,_,s⟩ := Core.assembleSub (f outputs (List.Subset.refl _)) o
  exact ⟨G,⟨w,r⟩,s⟩


theorem quiet_proj (x : Mask) : Triple.quiet (x &&& activeBits) = Triple.quiet x := by
  have a : act (x &&& activeBits) = act x := by
    unfold act activeBits
    rw [show x &&& (stripe 0 ||| stripe 3 ||| stripe 7) &&& (stripe 0 ||| stripe 3) =
      x &&& (stripe 0 ||| stripe 3) by bv_decide]
  have b : Triple.high (x &&& activeBits) = Triple.high x := by unfold Triple.high activeBits;bv_decide
  simp only [Triple.quiet,a,b]

theorem quiet_other (x : Mask) : Triple.quiet (x &&& ~~~activeBits) := by
  simp only [Triple.quiet,Triple.act,Triple.high,Bool.and_eq_true,Bool.not_eq_true',bne_eq_false_iff_eq,beq_iff_eq]
  unfold activeBits
  bv_decide

theorem fresh_part (g : Gate) : charged (part activeBits g) = charged g ∧
    Triple.helper (part activeBits g) = Triple.helper g := by
  have q1 : Triple.quiet (part activeBits g).1 = Triple.quiet g.1 := quiet_proj _
  have q2 : Triple.quiet (part activeBits g).2 = Triple.quiet g.2 := quiet_proj _
  have q (i : Nat) (h : i = 0 ∨ i = 3 ∨ i = 7) :
      nib i (val (part activeBits g)) = nib i (val g) := by
    rw [part_val]
    unfold nib activeBits stripe
    rcases h with rfl|rfl|rfl <;> bv_decide
  have a : act (val (part activeBits g)) = act (val g) := by
    rw [part_val]
    unfold act activeBits
    rw [show val g &&& (stripe 0 ||| stripe 3 ||| stripe 7) &&& (stripe 0 ||| stripe 3) =
      val g &&& (stripe 0 ||| stripe 3) by bv_decide]
  have l : Triple.quiet (val (part activeBits g)) = Triple.quiet (val g) := by
    rw [part_val,quiet_proj]
  simp only [charged,Seventh.incoming,Triple.helper,Triple.terminal,face,Triple.live,Triple.feed,
    q1,q2,a,l,q 0 (by decide),q 3 (by decide),q 7 (by decide),and_self]

theorem filter_project (f : Gate → Bool) (a : ∀ g, f (part activeBits g) = f g)
    (F : List Gate) : (F.map (part activeBits)).filter f = (F.filter f).map (part activeBits) := by
  induction F with
  | nil => rfl
  | cons g G ih =>
    simp only [List.map_cons,List.filter_cons,a,ih]
    split <;> rfl

theorem charges (g : Gate) (d : charged g = false) : Triple.helper g = false := by
  have n : act (val g) → Triple.quiet (val g) = false := fun e => by simp [Triple.quiet,e]
  unfold charged Seventh.incoming at d
  unfold Triple.helper Triple.live Triple.feed
  grind only

theorem clean (F : List Gate) :
    (outputs.map finish).filter charged = [] ∧ (F.map (part (~~~activeBits))).filter charged = [] := by
  have a : (outputs.map finish).filter charged = [] := by native_decide
  refine ⟨a,?_⟩
  rw [List.filter_eq_nil_iff]
  intro g m
  obtain ⟨h,_,rfl⟩ := List.mem_map.mp m
  simp [charged,part_val,quiet_other]

theorem sub (p : Valid F) :
    ∃ G, Valid G ∧ (G.filter Triple.helper).length ≤ (F.filter Triple.helper).length ∧
    ((G.filter charged).map val).Sublist (((F.filter charged).map val).map key) := by
  obtain ⟨G,v,s⟩ := prep p
  have t := (s.filter charged).map val
  have u := (s.filter Triple.helper).length_le
  obtain ⟨a,b⟩ := clean F
  have none (L : List Gate) (c : L.filter charged = []) : L.filter Triple.helper = [] := by
    rw [List.filter_eq_nil_iff] at c ⊢
    intro g m
    simpa using charges g (by simpa using c _ m)
  rw [List.filter_append,none _ a,List.nil_append,List.filter_append,none _ b,List.append_nil,
    filter_project _ (fun g => (fresh_part g).2),List.length_map] at u
  rw [List.filter_append,a,List.nil_append,List.filter_append,b,List.append_nil,
    filter_project _ (fun g => (fresh_part g).1),List.map_map] at t
  refine ⟨G,v,u,?_⟩
  rw [List.map_map]
  have same : val ∘ part activeBits = key ∘ val := by
    funext g
    exact part_val _ _
  rwa [same] at t

theorem unique (p : Routes.Valid F) (n : (F.filter Triple.helper).length ≤ 10)
    (t : (F.filter Triple.terminal).length ≤ 16)
    (h : (F.filter Seventh.highOnly).length ≤ 7) : (roots F).Nodup := by
  obtain ⟨G,v,r,s⟩ := sub p
  have lo : 33 ≤ (G.filter charged).length := by
    rw [split_charge]
    have := Shear.seven v (Nat.le_trans r n)
    have := joint26 v
    omega
  have hi : (F.filter charged).length ≤ 33 := by
    rw [split_charge]
    have := Triple.extraCost F
    omega
  have eq := s.eq_of_length_le (by simp only [List.length_map];omega)
  have q : (inputs.filter (fun x => !Triple.quiet x)).map key =
      inputs.filter (fun x => !Triple.quiet x) := by native_decide
  unfold roots
  rw [List.map_append,q]
  change ((((F.filter charged).map val).map key) ++ inputs.filter (fun x => !Triple.quiet x)).Nodup
  rw [←eq]
  refine List.Nodup.sublist ?_ (wiresND v.fr)
  exact List.Sublist.append (List.filter_sublist.map val) List.filter_sublist
end
end MC.Cut.Strip.Fold.Triad.Exterior
