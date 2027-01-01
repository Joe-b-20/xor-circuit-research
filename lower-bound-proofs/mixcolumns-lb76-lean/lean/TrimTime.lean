import TrimPath
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
namespace Trim
variable {q : Gate → Gate}

/-- Replacing a gate's arguments by earlier ancestors of its arguments
    cannot enlarge any block's nonstage ancestry. -/
theorem compatVolume (p : Valid F) (w : Compatible F q) : volume (F.map q) ≤ volume F := by
  have inc := (compatValid p w).2
  have localBound (r) (g) (m : sees (F.map q) r (q g)) : sees F r g := by
    obtain ⟨n,i,s,a,y,d,h⟩ := of_decide_eq_true m
    rw [w.1] at n h
    exact decide_eq_true ⟨fun v => n (inc v),i,s,a,y,d,oldPath w h⟩
  have point (r : Nat) (L : List Gate) :
      ((L.map q).filter (sees (F.map q) r)).length ≤ (L.filter (sees F r)).length := by
    induction L with
    | nil => simp
    | cons g L ih =>
      rw [List.map_cons,List.filter_cons,List.filter_cons]
      by_cases a : sees (F.map q) r (q g)
      · rw [if_pos a,if_pos (localBound _ _ a)];simpa using ih
      rw [if_neg a];split
      · exact Nat.le_succ_of_le ih
      exact ih
  unfold volume
  generalize blocks = K
  induction K with
  | nil => simp
  | cons r K ih =>
    rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (point r F) ih

/-- The generation time of a wire, with primary inputs assigned time zero. -/
def stamp : List Gate → Mask → Nat
  | [], _ => 0
  | g :: L,x => if x = val g then L.length + 1 else stamp L x

def fee (F : List Gate) (g : Gate) := max (stamp F g.1) (stamp F g.2)
def clock (F : List Gate) := (F.map (fee F)).sum

theorem stampBound (F : List Gate) (x : Mask) : stamp F x ≤ F.length := by
  induction F with
  | nil => exact Nat.le_refl _
  | cons g L ih => rw [stamp,List.length_cons];split <;> omega

theorem stampOld (w : Compatible F q) (L : List Gate) (x : Mask) :
    stamp (L.map q) x = stamp L x := by
  induction L with
  | nil => rfl
  | cons h L ih => rw [List.map_cons,stamp,stamp,List.length_map,w.1,ih]

theorem stampEarly (wf : wellFormed F) (fr : Fresh F) (m : g ∈ F) :
    stamp F g.1 < stamp F (val g) ∧ stamp F g.2 < stamp F (val g) := by
  induction F with
  | nil => contradiction
  | cons h L ih =>
    obtain ⟨⟨a,b⟩,t⟩ := wf_cons.mp wf
    have prev (x) (v : x ∈ wires L) : stamp (h::L) x = stamp L x := by
      rw [stamp,if_neg (show x ≠ val h from fun z => fr.1 (z ▸ v))]
    rcases List.mem_cons.mp m with rfl|s
    · rw [prev _ a,prev _ b,stamp,if_pos rfl]
      exact ⟨Nat.lt_succ_of_le (stampBound _ _),Nat.lt_succ_of_le (stampBound _ _)⟩
    have u := prev _ (allWires t s (by simp [eqn] : g.1 ∈ eqn g))
    have v := prev _ (allWires t s (by simp [eqn] : g.2 ∈ eqn g))
    have k := prev _ (allWires t s (by simp [eqn] : val g ∈ eqn g))
    rw [u,v,k];exact ih t fr.2 s

theorem costDrop (w : Compatible F q) (all : ∀ j ∈ F, fee F (q j) ≤ fee F j)
    (m : g ∈ F) (k : fee F (q g) < fee F g) : clock (F.map q) < clock F := by
  have point (j) : fee (F.map q) (q j) = fee F (q j) := by
    unfold fee;rw [stampOld w,stampOld w]
  suffices ∀ L : List Gate, L ⊆ F →
      ((L.map q).map (fee (F.map q))).sum ≤ (L.map (fee F)).sum ∧
      (g ∈ L → ((L.map q).map (fee (F.map q))).sum < (L.map (fee F)).sum) from
    (this F (List.Subset.refl _)).2 m
  intro L
  induction L with
  | nil => simp
  | cons j L ih =>
    intro sub
    obtain ⟨u,v⟩ := List.cons_subset.mp sub
    obtain ⟨b,d⟩ := ih v
    have e := all j u
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,point]
    constructor
    · omega
    intro z
    rcases List.mem_cons.mp z with rfl|z
    · omega
    have := d z;omega

structure Timely (F : List Gate) : Prop extends Least F where
  early : ∀ G, Least G → clock F ≤ clock G

theorem timely (h : Computes G) : ∃ F, Timely F ∧ F.length ≤ G.length := by
  obtain ⟨K,k,_⟩ := minimum h
  obtain ⟨F,p,d⟩ := smallest Least clock K k
  exact ⟨F,⟨p,d⟩,p.shortest G h⟩

theorem noEarlier (p : Timely F) (m : g ∈ F) (v : val h = val g)
    (e : source F g h.1 ∧ source F g h.2)
    (a : fee F h < fee F g) : False := by
  let q := fun j : Gate => if j = g then h else j
  have w : Compatible F q := by
    constructor
    · intro j;unfold q;split
      next t => rw [t,v]
      exact rfl
    intro j _
    unfold q;split
    next t => rw [t];exact e
    exact ⟨.inl .here,.inr .here⟩
  have ok := (compatValid p.valid w).1
  have count : (F.map q).length = F.length := List.length_map q
  have target : Least (F.map q) :=
    ⟨ok,fun H f => count.symm ▸ p.shortest H f,
      fun H f o => Nat.le_trans (compatVolume p.valid w) (p.narrow H f (o.trans count))⟩
  have weak (j : Gate) (_ : j ∈ F) : fee F (q j) ≤ fee F j := by
    by_cases u : j = g
    · simpa [q,u] using Nat.le_of_lt a
    simp [q,u]
  exact Nat.not_lt_of_le (p.early _ target) (costDrop w weak m (by simpa [q] using a))

end Trim
end
end MC.Cut.Strip.Fold.Triad.Core
