import QuietBonus
import RootReplay

/-!
For each projected key either move its centre as new entries appear, or
choose a single fixed translation. At fixed keys, demand is tracked on
individual physical wires. At moving keys a demand concerns a whole
class and only later attachments need a gate in the rebuilt program.
-/
namespace MC.Cut.Strip.Fold.Triad.Hybrid
open MC.Centres MC.Sharing
open MC.QuietGauge (free coherent)
open Exterior (key keyZero keyAdd bucket charged)
open Seventh (incoming)
open Triple (quiet)
open Classical
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
noncomputable section

structure Choice where
  moving : Mask → Bool
  offset : Mask → Mask
  rest : ¬moving 0
  zero : offset 0 = 0
  init : ∀ x ∈ inputs, free (x ^^^ offset (key x))

def image (s : Choice) (x : Mask) := x ^^^ s.offset (key x)

variable {s : Choice} {F G H : List Gate} {k x y : Mask} {g : Gate} {D E : Word}

/-- For a moving key, only an attachment calls for earlier values. For a
fixed key, demand stops when the image is zero or already an input. -/
def need (s : Choice) (g : Gate) (D : Word) :=
  if s.moving (key (val g)) then key (val g) ∈ D.map key ∧ incoming g
  else val g ∈ D ∧ ¬free (image s (val g))

def ask (s : Choice) (g : Gate) (D : Word) :=
  if need s g D then g.1 :: g.2 :: D else D

/-- Only actual demands impose a consistency condition. -/
def valid (s : Choice) : List Gate → Word → Prop
  | [], _ => True
  | g::F, D => valid s F (ask s g D) ∧
    (if s.moving (key (val g)) then
       key (val g) ∈ D.map key → ¬incoming g → bucket F (key (val g)) = [] ∨ val g ∈ wires F
     else need s g D →
       key (val g) = 0 ∨ (¬s.moving (key g.1) ∧ ¬s.moving (key g.2) ∧ coherent (image s) g))

def fee (s : Choice) (g : Gate) (F : List Gate) (D : Word) :=
  if need s g D then
    if s.moving (key (val g)) then
      if 3 ≤ (bucket F (key (val g))).length then 1 else 0
    else if (¬s.moving (key g.1) ∧ ¬s.moving (key g.2)) ∧
        (image s (val g) = image s g.1 ∨ image s (val g) = image s g.2) then 0 else 1
  else 0

def cost (s : Choice) : List Gate → Word → Nat
  | [], _ => 0
  | g::F, D => cost s F (ask s g D) + fee s g F D

private structure State (s : Choice) (D : Word) (F G : List Gate) : Prop where
  wf : wellFormed G
  fixed : ∀ x ∈ D, x ∈ wires F → ¬s.moving (key x) → Has G (image s x)
  moving : ∀ k ∈ D.map key, s.moving k → Centred G (bucket F k)

private theorem bucketMem : x ∈ bucket F k ↔ x ∈ wires F ∧ key x = k := by
  simp [bucket]

private theorem copyFree (h : free x) (G : List Gate) : Has G x :=
  h.imp_right (List.mem_append_right _)

private theorem start (s : Choice) (D : Word) : State s D [] [] := by
  refine ⟨rfl,fun _ _ h _ => copyFree (s.init _ h) _,?_⟩
  intro k _ n x m
  refine ⟨x,m,?_⟩
  intro y r
  obtain ⟨a,b⟩ := bucketMem.mp m
  obtain ⟨c,d⟩ := bucketMem.mp r
  have check : inputs.all (fun u => inputs.all (fun v =>
      decide (key u ≠ 0 → key u = key v → u = v))) := by native_decide
  have e := of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp check x a) y c)
    (by intro t;rw [←b,t] at n;exact s.rest n) (b.trans d.symm)
  left;bv_decide

private theorem done (r : State s (ask s g D) F G) (w : wellFormed H) (e : Extends G H)
    (fx : val g ∈ D → ¬s.moving (key (val g)) → Has H (image s (val g)))
    (mo : key (val g) ∈ D.map key → s.moving (key (val g)) →
      Centred H (val g :: bucket F (key (val g)))) : State s D (g::F) H := by
  have sub : D ⊆ ask s g D := by
    rw [ask];split
    · exact fun _ m => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)
    exact List.Subset.refl _
  refine ⟨w,?_,?_⟩
  · intro x a b t
    rcases List.mem_cons.mp b with rfl|j
    · exact fx a t
    exact e _ (r.fixed _ (sub a) j t)
  intro k m n
  by_cases j : key (val g) = k
  · subst k
    have q : bucket (g::F) (key (val g)) = val g :: bucket F (key (val g)) := by
      change ((val g)::wires F).filter (fun x => key x == key (val g)) = _
      simp [bucket]
    rw [q]; exact mo m n
  have q : bucket (g::F) k = bucket F k := by
    change ((val g)::wires F).filter (fun x => key x == k) = _
    simp [j,bucket]
  rw [q]
  exact (r.moving _ (List.map_subset _ sub m) n).weaken e

private theorem quietImage (s : Choice) (q : key x = 0) : image s x = x := by
  rw [image,q,s.zero];simp

private theorem entry (r : State s (g.1::g.2::D) F G) (a : g.1 ∈ wires F) (b : g.2 ∈ wires F)
    (n : s.moving (key (val g))) (i : incoming g) (m : key (val g) ∈ D.map key) :
    ∃ H, wellFormed H ∧ H.length ≤ G.length +
      (if 3 ≤ (bucket F (key (val g))).length then 1 else 0) ∧
      Extends G H ∧ Centred H (val g :: bucket F (key (val g))) := by
  have p : ∃ x ∈ bucket F (key (val g)), Has G (val g ^^^ x) := by
    rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp i).2 with l|h
    · have z := (keyZero _).mp l
      refine ⟨g.2,bucketMem.mpr ⟨b,by rw [val,keyAdd,z];bv_decide⟩,?_⟩
      rw [show val g ^^^ g.2 = g.1 by unfold val;bv_decide,←quietImage s z]
      exact r.fixed _ List.mem_cons_self a (by rw [z];exact s.rest)
    have z := (keyZero _).mp h
    refine ⟨g.1,bucketMem.mpr ⟨a,by rw [val,keyAdd,z];bv_decide⟩,?_⟩
    rw [show val g ^^^ g.1 = g.2 by unfold val;bv_decide,←quietImage s z]
    exact r.fixed _ (by simp) b (by rw [z];exact s.rest)
  obtain ⟨x,mem,d⟩ := p
  exact attach r.wf (r.moving _ (by simp [m]) n) mem d

private theorem fixedStep (r : State s (g.1::g.2::D) F G) (a : g.1 ∈ wires F) (b : g.2 ∈ wires F)
    (l : key (val g) = 0 ∨ (¬s.moving (key g.1) ∧ ¬s.moving (key g.2) ∧ coherent (image s) g)) :
    ∃ H, wellFormed H ∧ Extends G H ∧ Has H (image s (val g)) ∧
      H.length ≤ G.length + (if (¬s.moving (key g.1) ∧ ¬s.moving (key g.2)) ∧
        (image s (val g) = image s g.1 ∨ image s (val g) = image s g.2) then 0 else 1) := by
  by_cases easy : (¬s.moving (key g.1) ∧ ¬s.moving (key g.2)) ∧
      (image s (val g) = image s g.1 ∨ image s (val g) = image s g.2)
  · refine ⟨G,r.wf,MC.Centres.refl _,?_,by omega⟩
    rcases easy.2 with u|v
    · rw [u];exact r.fixed _ List.mem_cons_self a easy.1.1
    rw [v];exact r.fixed _ (by simp) b easy.1.2
  rw [if_neg easy]
  have sum (u : ¬s.moving (key g.1)) (v : ¬s.moving (key g.2)) (t : coherent (image s) g) :
      ∃ H, wellFormed H ∧ Extends G H ∧ Has H (image s (val g)) ∧ H.length ≤ G.length + 1 := by
    obtain ⟨H,w,k,e,q⟩ := step r.wf (r.fixed _ List.mem_cons_self a u) (r.fixed _ (by simp) b v)
    exact ⟨H,w,e,by rw [show image s (val g) = _ from t];exact q,k⟩
  rcases l with q|⟨u,v,t⟩
  · have eq : key g.1 = key g.2 := by rw [val,keyAdd] at q;bv_decide
    by_cases m : s.moving (key g.1)
    · have h : g.1 ∈ bucket F (key g.1) := bucketMem.mpr ⟨a,rfl⟩
      obtain ⟨c,_,d⟩ := r.moving _ (by simp) m _ h
      obtain ⟨H,w,k,e,j⟩ := step r.wf (d _ h) (d _ (bucketMem.mpr ⟨b,eq.symm⟩))
      rw [show g.1 ^^^ c ^^^ (g.2 ^^^ c) = val g by unfold val;bv_decide] at j
      exact ⟨H,w,e,by rw [quietImage s q];exact j,k⟩
    apply sum m (by rwa [←eq])
    unfold coherent
    rw [quietImage s q,image,image,eq,val];bv_decide
  exact sum u v t

private theorem construct (w : wellFormed F) (h : valid s F D) :
    ∃ G, State s D F G ∧ G.length ≤ cost s F D := by
  induction F generalizing D with
  | nil => exact ⟨[],start s D,by simp [cost]⟩
  | cons g F ih =>
    obtain ⟨⟨a,b⟩,u⟩ := wf_cons.mp w
    rw [valid] at h
    obtain ⟨G,r,k⟩ := ih u h.1
    rw [cost,fee]
    have rule := h.2
    by_cases j : s.moving (key (val g))
    · rw [if_pos j] at rule
      by_cases n : need s g D
      · have p : key (val g) ∈ D.map key ∧ incoming g := by simpa [need,j] using n
        have f := r
        rw [ask,if_pos n] at f
        obtain ⟨H,z,bh,e,c⟩ := entry f a b j p.2 p.1
        refine ⟨H,done r z e (fun _ q => False.elim (q j)) (fun _ _ => c),?_⟩
        rw [if_pos n,if_pos j];omega
      refine ⟨G,done r r.wf (MC.Centres.refl _) (fun _ q => False.elim (q j)) ?_,by omega⟩
      intro m _
      have q : ¬incoming g := fun v => n (by simp [need,j,m,v])
      rcases rule m q with t|t
      · rw [t];exact MC.Centres.singleton _ _
      have mem : val g ∈ bucket F (key (val g)) := bucketMem.mpr ⟨t,rfl⟩
      rw [ask,if_neg n] at r
      obtain ⟨c,v,f⟩ := r.moving _ m j _ mem
      intro _ _
      refine ⟨c,List.mem_cons_of_mem _ v,?_⟩
      intro y p
      rcases List.mem_cons.mp p with rfl|z
      · exact f _ mem
      exact f _ z
    rw [if_neg j] at rule
    by_cases n : need s g D
    · have f := r
      rw [ask,if_pos n] at f
      obtain ⟨H,z,e,d,bh⟩ := fixedStep f a b (rule n)
      refine ⟨H,done r z e (fun _ _ => d) (fun _ y => False.elim (j y)),?_⟩
      rw [if_pos n,if_neg j];omega
    refine ⟨G,done r r.wf (MC.Centres.refl _) ?_ (fun _ y => False.elim (j y)),by omega⟩
    intro v _
    apply copyFree
    exact Classical.byContradiction (fun f => n (by simp [need,j,v,f]))

/-- Only demanded fixed wires and demanded moving classes contribute to
    this bound. Every successful replay yields the same twelve target rows. -/
theorem reconstruct (ok : Computes F) (h : valid s F QuietMap.targets) :
    ∃ G, wellFormed G ∧ QuietMap.targets ⊆ wires G ∧ G.length ≤ cost s F QuietMap.targets := by
  obtain ⟨G,r,k⟩ := construct ok.1 h
  refine ⟨G,r.wf,?_,k⟩
  intro x m
  have d : QuietMap.targets.all (fun x => outputs.contains x && decide (x ≠ 0 ∧ key x = 0)) := by
    native_decide
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp d x m)
  obtain ⟨n,j⟩ := of_decide_eq_true b
  have t := r.fixed _ m (ok.2 _ (List.contains_iff_mem.mp a)) (by rw [j];exact s.rest)
  rw [quietImage s j] at t
  exact t.resolve_left n

theorem lower (ok : Computes F) (h : valid s F QuietMap.targets) :
    34 ≤ cost s F QuietMap.targets := by
  obtain ⟨_,w,t,k⟩ := reconstruct ok h
  exact Nat.le_trans (QuietMap.lower34 w t) k

/-- Equivalently, this many actual gates must remain in the submitted circuit. -/
def saved (s : Choice) (F : List Gate) := F.length - cost s F QuietMap.targets

theorem physical (ok : Computes F) (h : valid s F QuietMap.targets) :
    34 + saved s F ≤ F.length := by
  have := lower ok h
  have count (G : List Gate) (E : Word) : cost s G E ≤ G.length := by
    induction G generalizing E with
    | nil => simp [cost]
    | cons g G ih =>
      have := ih (ask s g E)
      have t : fee s g G E ≤ 1 := by unfold fee;repeat' first | omega | split
      rw [cost,List.length_cons]
      omega
  have := count F QuietMap.targets
  unfold saved
  omega

theorem endpoint (ok : Computes F) (h : valid s F QuietMap.targets) (b : F.length ≤ 76) :
    saved s F ≤ 42 := by
  have := physical ok h
  omega

end
end MC.Cut.Strip.Fold.Triad.Hybrid
