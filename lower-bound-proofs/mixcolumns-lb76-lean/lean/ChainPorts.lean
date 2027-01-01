import PayPivot
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate}

theorem bottomAbsent (p : Least F) (q : r ∈ blocks) (w : Window (singleBlock r) M)
    (e : F.filter (across F whole (singleBlock r)) = [c,b,a])
    (d : ForcedChain F (singleBlock r) M a b c) :
    ¬port F (singleBlock r) (val a) ∧ ¬port F (singleBlock r) (val b) := by
  obtain ⟨u,j,t,k,eq,mu,_,mt,_⟩ := d.mix
  obtain ⟨x,sx,hx,_⟩ := d.next
  obtain ⟨y,sy,hy,_⟩ := d.link
  have au : exterior M (val a) ^^^ val a = u := by unfold exterior;rw [eq.eq];bv_decide
  have ab : val a ^^^ val b = x := by rw [hx.eq];bv_decide
  have bc : val b ^^^ val c = y := by rw [hy.eq];bv_decide
  have ac : val c ^^^ val a = val (x,y) := by change val c ^^^ val a = x ^^^ y;bv_decide
  have bu : exterior M (val a) ^^^ val b = val (u,x) := by change exterior M (val a) ^^^ val b = u ^^^ x;bv_decide
  constructor
  · apply chargePivot p q w e d (val a) (x,y) sx sy (by simp)
    intro z m
    simp only [List.mem_cons,List.not_mem_nil,or_false] at m
    rcases m with rfl|rfl|rfl|rfl
    · rw [show val a ^^^ val a = 0 by bv_decide]
      exact List.mem_cons_of_mem _ List.mem_cons_self
    · rw [BitVec.xor_comm,ab]
      exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ sx)
    · rw [ac];exact List.mem_cons_self
    rw [au];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ j)
  apply chargePivot p q w e d (val b) (u,x) j sx (by simp)
  intro z m
  simp only [List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with rfl|rfl|rfl|rfl
  · rw [ab];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ sx)
  · rw [show val b ^^^ val b = 0 by bv_decide]
    exact List.mem_cons_of_mem _ List.mem_cons_self
  · rw [BitVec.xor_comm,bc];exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ sy)
  rw [bu];exact List.mem_cons_self

theorem chainPorts (p : Least F) (q : r ∈ blocks) (w : Window (singleBlock r) M)
    (e : F.filter (across F whole (singleBlock r)) = [c,b,a])
    (d : ForcedChain F (singleBlock r) M a b c) :
    port F (singleBlock r) (val c) ∧
    (∀ x, port F (singleBlock r) x → x &&& M ≠ x →
      x = val c ∨ x = exterior M (val a)) := by
  let B := singleBlock r
  obtain ⟨oa,ob⟩ := bottomAbsent p q w e d
  have cover (x) (m : port F B x) (v : x &&& M ≠ x) : x = val c ∨ x = exterior M (val a) := by
    by_cases u : x ∈ 0 :: stage F
    · exact .inr (d.only _ ⟨m,u,v⟩)
    obtain ⟨g,k,rfl,t⟩ := sharedSource p B x m.1 m.2 u
    have s : g ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨k,t⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at s
    rcases s with rfl|rfl|rfl
    · exact .inl rfl
    · exact (ob m).elim
    exact (oa m).elim
  obtain ⟨y,u,n,l⟩ := otherPort ⟨p.valid.ok,p.shortest⟩ w d.source.1 d.source.2.2
  exact ⟨(cover _ u l |>.resolve_right n) ▸ u,cover⟩

theorem singletonChain (p : Least F) (q : r ∈ blocks) (w : Window (singleBlock r) M)
    (cap : bridges F (singleBlock r) ≤ 3)
    (live : 2 ≤ ((F.filter (across F whole (singleBlock r))).filter (changedLive M)).length) :
    ∃ a b c, F.filter (across F whole (singleBlock r)) = [c,b,a] ∧
      ForcedChain F (singleBlock r) M a b c ∧
      ¬port F (singleBlock r) (val a) ∧ ¬port F (singleBlock r) (val b) ∧
      port F (singleBlock r) (val c) ∧
      (∀ x, port F (singleBlock r) x → x &&& M ≠ x →
        x = val c ∨ x = exterior M (val a)) := by
  obtain ⟨a,b,c,e,d⟩ := forceChain p w cap live
  obtain ⟨u,v⟩ := bottomAbsent p q w e d
  exact ⟨a,b,c,e,d,u,v,chainPorts p q w e d⟩

#print axioms singletonChain
end
end MC.Cut.Strip.Fold.Triad.Core
