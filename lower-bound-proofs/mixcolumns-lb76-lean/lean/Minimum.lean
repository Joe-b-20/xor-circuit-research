import DistinctEdges
import Witness
namespace MC.Reverse
open MC.Short MC.Sharing MC.Innovations
set_option maxHeartbeats 4000000
set_option maxRecDepth 6000

def outside (t : Bool) (g : Gate) := kind t (val g) == K.other

theorem account (t : Bool) (gs : List Gate) :
    invoice t gs = 26 * ((gs.filter (hit t)).length : Int)
      + 8 * (((gs.filter (token t)).length : Int) - (gs.filter (bb t)).length)
      + (8 * (gs.filter (outside t)).length + 8 * (hh (core t) oddMask gs : Int)) := by
  induction gs with
  | nil => cases t <;> simp [invoice,hh]
  | cons g gs ih =>
    have step (p : Gate → Bool) :
        ((List.filter p (g::gs)).length : Int) =
        counted (p g) + (gs.filter p).length := by
      rw [List.filter_cons];unfold counted;split <;> simp <;> omega
    rw [show invoice t (g::gs) = due t g + invoice t gs by simp [invoice],
      ih,step,step,step,step,
      show hh (core t) oddMask (g::gs) = charge (core t) oddMask g + hh (core t) oddMask gs by simp [hh]]
    unfold due outside counted at *
    omega

theorem load_eq (t : Bool) (gs : List Gate) :
    8 * load t gs = invoice t gs + 6 * ((gs.filter (hit t)).length : Int) +
      16 * Y gs + 24 * X gs - 24 * (gs.length : Int) := by
  induction gs with
  | nil => simp [invoice,load,Y,X]
  | cons g gs ih =>
    have step : ((List.filter (hit t) (g::gs)).length : Int) =
        counted (hit t g) + (gs.filter (hit t)).length := by
      rw [List.filter_cons];unfold counted;split <;> simp <;> omega
    rw [show invoice t (g::gs) = due t g + invoice t gs by simp [invoice],
        show X (g::gs) = oo g + X gs by simp [X],
        show Y (g::gs) = ee g + Y gs by simp [Y],load_cons,step,List.length_cons]
    have := effort_eq t g
    omega

theorem hits {t : Bool} {gs : List Gate} (ok : Run t gs) : 32 ≤ (gs.filter (hit t)).length := by
  obtain ⟨p,_,_,_,l,_,n,_⟩ := endpoints t
  have b : (inputs ++ rows t).Nodup := n
  have ⟨_,nd,dis⟩ := List.nodup_append.mp b
  have sub : ∀ x ∈ rows t, x ∈ (gs.filter (hit t)).map val := by
    intro x hx
    have m : x ∈ core t := List.mem_append.mpr (.inr hx)
    have o := ok.2 m
    obtain ⟨g,k,rfl⟩ := List.mem_map.mp ((List.mem_append.mp o).resolve_right (fun i => dis _ i _ hx rfl))
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨k,beq_iff_eq.mpr ((kindB t _).mpr m)⟩,rfl⟩
  have le := Sharing.length_le nd sub
  rw [List.length_map,← p,primary,List.length_map,l] at le
  exact le

def Least (n : Nat) := ∀ t gs, Run t gs → n ≤ gs.length

theorem minimal {t : Bool} {gs : List Gate} (ok : Run t gs) :
    ∃ b L, Run b L ∧ Least L.length ∧ L.length ≤ gs.length := by
  suffices ∀ n, ∀ t gs, Run t gs → gs.length ≤ n →
      ∃ b L, Run b L ∧ Least L.length ∧ L.length ≤ gs.length from
    this _ t gs ok (Nat.le_refl _)
  intro n
  induction n with
  | zero => exact fun t gs o e => ⟨t,gs,o,fun _ _ _ => by omega,Nat.le_refl _⟩
  | succ n ih =>
    intro t gs o l
    by_cases m : ∃ b L, Run b L ∧ L.length < gs.length
    · obtain ⟨b,L,w,h⟩ := m
      obtain ⟨a,S,s,f,k⟩ := ih b L w (by omega)
      exact ⟨a,S,s,f,by omega⟩
    exact ⟨t,gs,o,fun a S s => Nat.le_of_not_lt (fun h => m ⟨a,S,s,h⟩),Nat.le_refl _⟩

theorem freshLeast {t : Bool} {gs : List Gate} (ok : Run t gs) (m : Least gs.length) :
    Fresh gs := by
  obtain ⟨L,w,f,l,e⟩ := prune ok.1
  have n := m t L ⟨w,fun x a => (e x).mpr (ok.2 a)⟩
  have z : (wires L).Nodup := by
    clear e l n w
    induction L with
    | nil => exact (List.nodup_append.mp (endpoints t).2.2.2.2.2.2.1).1
    | cons g L ih => exact List.nodup_cons.mpr ⟨f.1,ih f.2⟩
  have nd : (wires gs).Nodup := by
    have lift : ∀ x ∈ wires L, x ∈ distinct (wires gs) :=
      fun x a => mem_distinct.mpr ((e x).mp a)
    have upper := Sharing.length_le z lift
    have lower : (wires gs).length ≤ (distinct (wires gs)).length := by
      unfold wires at *;simp only [List.length_append,List.length_map] at *;omega
    generalize wires gs = W at lower ⊢
    induction W with
    | nil => exact List.nodup_nil
    | cons a W ih =>
      have le := Sharing.length_le (distinct_nodup W) (ys:=W) (fun _ h => mem_distinct.mp h)
      rw [distinct,List.length_cons] at lower
      split at lower
      · omega
      · rename_i p
        exact List.nodup_cons.mpr ⟨p,ih (Nat.le_of_succ_le_succ lower)⟩
  clear e l n z w f m ok
  induction gs with
  | nil => trivial
  | cons g gs ih =>
    obtain ⟨a,b⟩ := List.nodup_cons.mp nd
    exact ⟨a,ih b⟩

theorem iterate {t : Bool} {gs : List Gate} {u : Int}
    (ok : Run t gs) (m : Least gs.length) (p : Bill gs (billKey t) u) :
    ∃ ds v, Run (!t) ds ∧ Bill ds (billKey (!t)) v ∧ ds.length = gs.length ∧
      invoice t gs + u ≤ 12 * (gs.length : Int) + v ∧
      (invoice t gs + u = 12 * (gs.length : Int) + v →
        v = 12*X ds + 10*Y ds ∧ 2*Y ds = load t gs) ∧
      load t gs ≤ 2*Y ds ∧
      ∀ f, 2*(2*Y ds - load t gs) + 6*pressure t f gs ≤
         12 * (gs.length : Int) + v - (invoice t gs + u) := by
  have fr := freshLeast ok m
  obtain ⟨ds,r,v,q,a,b,l,h⟩ := transpose ok fr
  have e : ds.length = gs.length := Nat.le_antisymm l (m _ _ q)
  rw [p.unique a ok.1 fr]
  exact ⟨ds,v,q,b,e,h e⟩

end MC.Reverse
namespace MC

theorem asRun {gs : List Gate} (hc : Computes gs) : Reverse.Run false gs := by
  refine ⟨hc.1,?_⟩
  intro x m
  change x ∈ inputs ++ outputs at m
  rcases List.mem_append.mp m with i|o
  · exact List.mem_append.mpr (.inr i)
  exact hc.2 x o

end MC
