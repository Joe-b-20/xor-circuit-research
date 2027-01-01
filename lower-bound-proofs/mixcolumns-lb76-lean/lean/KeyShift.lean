import RowSupport
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}
open TwoHoles Core.Trim
variable {K : Mask} {c : Mask → Bool} {G : List Gate}

def focus (F : List Gate) (K : Mask) :=
  ∀ g ∈ F.filter incoming, edge g &&& in12 ≠ 0 → key (val g) = K

/-- The extra bit chooses between a key and its translate by K. -/
def tilt (K : Mask) (c : Mask → Bool) (x : Mask) :=
  if c x then key x ^^^ K else key x

def used (K : Mask) (c : Mask → Bool) (g : Gate) :=
  charged g && key (val g) != K && tilt K c g.1 != 0 && tilt K c g.2 != 0

def bitCost (K : Mask) (L : Word) := if K ∈ L then 1 else 0

structure Character (c : Mask → Bool) : Prop where
  linear : ∀ x y, c (x ^^^ y) = (c x ^^ c y)
  support : ∀ x : Mask, x &&& in12 = 0 → c x = false

private theorem tiltAdd (b : Character c) (K x y : Mask) :
    tilt K c (x ^^^ y) = tilt K c x ^^^ tilt K c y := by
  unfold tilt
  rw [keyAdd,b.linear]
  cases c x <;> cases c y <;> simp <;> bv_decide

theorem tiltPair (c : Mask → Bool) (K x : Mask) :
    tilt K c x = key x ∨ tilt K c x = key x ^^^ K := by unfold tilt; split <;> simp

private theorem kTilt (e : key x = K) (h : K ∈ wires0 G) : tilt K c x ∈ wires0 G := by
  have z : (0 : Mask) ∈ wires0 G := List.mem_append_right _ List.mem_cons_self
  unfold tilt
  rw [e,BitVec.xor_self]
  split <;> assumption

private def ready (K : Mask) (c : Mask → Bool) (G : List Gate) (x : Mask) :=
  ¬quiet x → tilt K c x ∈ wires0 G ∧ (K ∈ wires0 G ∨ (key x ≠ K ∧ tilt K c x = key x))

private theorem readyMore (r : ready K c G x) (s : wires0 G ⊆ wires0 F) :
    ready K c F x := fun n => ⟨s (r n).1,(r n).2.imp_left (fun m => s m)⟩

private theorem advance (b : Character c) (h : focus F K)
    (m : g ∈ F) (a : ready K c G g.1) (v : ready K c G g.2) (w : containsAll (0::inputs) G) :
    ∃ L, containsAll (0::inputs) L ∧ wires0 G ⊆ wires0 L ∧ ready K c L (val g) ∧ (∀ s ∈ L, s ∈ G ∨ (charged g ∧ val s = tilt K c (val g))) ∧
      L.length + bitCost K (wires0 G) ≤ G.length + bitCost K (wires0 L) + (if used K c g then 1 else 0) := by
  have old (r : ready K c G (val g)) : ∃ L, containsAll (0::inputs) L ∧ wires0 G ⊆ wires0 L ∧
      ready K c L (val g) ∧ (∀ s ∈ L, s ∈ G ∨ (charged g ∧ val s = tilt K c (val g))) ∧ L.length + bitCost K (wires0 G) ≤
        G.length + bitCost K (wires0 L) + (if used K c g then 1 else 0) :=
    ⟨G,w,List.Subset.refl _,r,fun _ u => .inl u,by omega⟩
  by_cases nv : quiet (val g)
  · exact old fun notq => (notq nv).elim
  by_cases inc : incoming g
  · obtain ⟨e,t,nt⟩ := edgeData inc
    have prev : ready K c G (tail g) := by unfold tail;split <;> assumption
    obtain ⟨r,u⟩ := prev nt
    apply old
    intro _
    by_cases k : key (val g) = K
    · have z := u.resolve_right fun q => q.1 (e.symm.trans k)
      exact ⟨kTilt k z,.inl z⟩
    have zero : edge g &&& in12 = 0 := Classical.byContradiction
      fun ne => k (h _ (List.mem_filter.mpr ⟨m,inc⟩) ne)
    have yt : c (val g) = c (tail g) := by
      have w := b.support _ zero
      rw [←t,b.linear] at w
      revert w
      cases c (val g) <;> cases c (tail g) <;> decide
    have eq : tilt K c (val g) = tilt K c (tail g) := by simp only [tilt,e,yt]
    rw [eq,e]
    exact ⟨r,u⟩
  have nq : ¬quiet g.1 ∧ ¬quiet g.2 := by simpa [incoming,nv] using inc
  obtain ⟨l,u⟩ := a nq.1
  obtain ⟨r,t⟩ := v nq.2
  have early (j : K ∉ wires0 G) : tilt K c (val g) = key (val g) := by
    rw [val,tiltAdd b,(u.resolve_left j).2,(t.resolve_left j).2,keyAdd]
  by_cases d : tilt K c (val g) ∈ wires0 G
  · apply old;intro _
    refine ⟨d,?_⟩
    by_cases j : K ∈ wires0 G
    · exact .inl j
    exact .inr ⟨fun eq => j ((early j).trans eq ▸ d : K ∈ wires0 G),early j⟩
  let z : Gate := (tilt K c g.1,tilt K c g.2)
  let L := z::G
  have eq : val z = tilt K c (val g) := (tiltAdd b K g.1 g.2).symm
  have sub : wires0 G ⊆ wires0 L := fun _ m => List.mem_cons_of_mem _ m
  have y : tilt K c (val g) ∈ wires0 L := List.mem_cons.mpr (.inl eq.symm)
  have gained (k : key (val g) = K) : K ∉ wires0 G ∧ K ∈ wires0 L := by
    have hn : K ∉ wires0 G := fun h => d (kTilt k h)
    exact ⟨hn,(early hn).trans k ▸ y⟩
  refine ⟨L,⟨l,r,w⟩,sub,fun _ => ⟨y,?_⟩,?_,?_⟩
  · by_cases j : K ∈ wires0 L
    · exact .inl j
    exact .inr ⟨fun k => j (gained k).2,early fun q => j (sub q)⟩
  · intro s m
    rcases List.mem_cons.mp m with rfl|u
    · exact .inr ⟨by simp [charged,nv,inc],eq⟩
    exact .inl u
  have len : L.length = G.length + 1 := rfl
  by_cases k : key (val g) = K
  · obtain ⟨i,j⟩ := gained k
    rw [bitCost,if_neg i,bitCost,if_pos j];omega
  have o : used K c g := by
    have pl : tilt K c g.1 ≠ 0#32 := by
      intro e;apply d;rw [val,tiltAdd b,e,BitVec.zero_xor];exact r
    have pr : tilt K c g.2 ≠ 0#32 := by
      intro e;apply d;rw [val,tiltAdd b,e,BitVec.xor_zero];exact l
    simp [used,charged,nv,inc,k,pl,pr]
  have le : bitCost K (wires0 G) ≤ bitCost K (wires0 L) := by
    unfold bitCost;split
    · rename_i j;rw [if_pos (sub j)];exact Nat.le_refl _
    exact Nat.zero_le _
  rw [if_pos o]
  omega

/-- Introduce K at most once. Before seeing K the visible computation
is unchanged. Afterwards a translated K wire is either K or zero. -/
private theorem construct (wf : wellFormed F) (b : Character c) (h : focus F K) :
    ∃ L, containsAll (0::inputs) L ∧ (∀ x ∈ wires F, ready K c L x) ∧
      (∀ g ∈ L, ∃ u ∈ F.filter charged, val g = tilt K c (val u)) ∧
      L.length + bitCost K inputs ≤ (F.filter (used K c)).length + bitCost K (wires0 L) := by
  induction F with
  | nil =>
    refine ⟨[],trivial,?_,by simp,?_⟩
    · intro x m q
      have z : inputs.all (fun y => quiet y || (key y == y && y &&& in12 == 0)) := by native_decide
      obtain ⟨e,a⟩ := Bool.and_eq_true_iff.mp
        ((Bool.or_eq_true_iff.mp (List.all_eq_true.mp z _ m)).resolve_left q)
      have eq : key x = x := eq_of_beq e
      have d : tilt K c x = key x := by simp [tilt,b.support _ (eq_of_beq a)]
      have v : x ∈ wires0 [] := List.mem_cons_of_mem _ m
      rw [d,eq]
      refine ⟨v,?_⟩;by_cases j : K ∈ wires0 []
      · exact .inl j
      exact .inr ⟨fun u => j (u ▸ v),rfl⟩
    · unfold bitCost
      simp only [wires0,List.map_nil,List.nil_append,List.mem_cons,List.filter_nil,List.length_nil,Nat.zero_add]
      split <;> split <;> grind
  | cons g F ih =>
    obtain ⟨⟨a,d⟩,s⟩ := wf_cons.mp wf
    have rest : focus F K := fun _ m => h _ ((List.Sublist.cons g
      (List.Sublist.refl _)).filter incoming |>.subset m)
    obtain ⟨G,w,u,prev,r⟩ := ih s rest
    obtain ⟨L,l,t,j,src,len⟩ := advance b h List.mem_cons_self (u _ a) (u _ d) w
    refine ⟨L,l,?_,?_,?_⟩
    · intro x m
      rcases List.mem_cons.mp m with rfl|m
      · exact j
      exact readyMore (u x m) t
    · intro y my
      rcases src y my with m|⟨n,o⟩
      · obtain ⟨x,r,e⟩ := prev _ m
        exact ⟨x,((List.Sublist.cons g (List.Sublist.refl F)).filter charged).subset r,e⟩
      exact ⟨g,List.mem_filter.mpr ⟨List.mem_cons_self,n⟩,o⟩
    rw [List.filter_cons]
    split
    · rename_i y; rw [if_pos y] at len;rw [List.length_cons];omega
    rename_i y; rw [if_neg y] at len;omega

theorem projectKeyTrace (p : Valid F) (b : Character c) (h : focus F K) (m : x ∈ wires F)
    (e : key x = K) (n : K ≠ 0) :
    ∃ L, containsAll (0::inputs) L ∧ K ∈ wires0 L ∧
      (∀ y ∈ wires F, ¬quiet y → tilt K c y ∈ wires0 L) ∧
      (∀ g ∈ L, ∃ u ∈ F.filter charged, val g = tilt K c (val u)) ∧
      L.length + bitCost K inputs ≤ (F.filter (used K c)).length + 1 := by
  obtain ⟨L,l,j,pv,t⟩ := construct p.ok.1 b h
  have z : ¬quiet x := fun q => n (e.symm.trans ((keyZero _).mp q))
  have a := (j x m z).2.resolve_right fun u => u.1 e
  have eq : bitCost K (wires0 L) = 1 := if_pos a
  rw [eq] at t
  exact ⟨L,l,a,fun _ m q => (j _ m q).1,pv,t⟩

theorem projectKey (p : Valid F) (b : Character c) (h : focus F K) (m : x ∈ wires F)
    (e : key x = K) (n : K ≠ 0) :
    ∃ L, containsAll (0::inputs) L ∧ K ∈ wires0 L ∧
      (∀ y ∈ wires F, ¬quiet y → tilt K c y ∈ wires0 L) ∧
      L.length + bitCost K inputs ≤ (F.filter (used K c)).length + 1 := by
  obtain ⟨L,l,u,r,_,s⟩ := projectKeyTrace p b h m e n
  exact ⟨L,l,u,r,s⟩
end MC.Cut.Strip.Fold.Triad.Exterior
