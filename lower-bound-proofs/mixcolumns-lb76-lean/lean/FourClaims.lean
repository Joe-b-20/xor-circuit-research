import QuietDouble
import ZeroParity

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical Physical
open Core.Trim Exterior
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
noncomputable section
variable {F : List Gate} {t u v h k z : Code} {L : List Code}

/-- Parity of the five signature bits. Every one of the eight targets is odd. -/
def oddKey (x : Code) := let y := sig x
  (y.getLsbD 4 ^^ y.getLsbD 5 ^^ y.getLsbD 6 ^^ y.getLsbD 7 ^^ y.getLsbD 8)

private theorem getRow (m : t ∈ goal) : row t := by
  simpa only [goal,List.mem_cons,List.not_mem_nil,or_false] using m

private theorem uniqueSig (a : row t) (b : row u) (s : sig t = sig u) : t = u := by
  unfold sig row Code at *;bv_decide

private theorem parityRow (a : row t) (s : sig h = sig t) : oddKey h := by
  unfold oddKey;rw [s];unfold row sig Code at *;bv_decide

private theorem crossKey (a : row (h ^^^ k)) : oddKey h ≠ oddKey k := by
  unfold oddKey row sig Code at *;bv_decide

private theorem zeroPair (_a : row (h ^^^ k)) (s : sig h = 0) :
    sig k = sig (h ^^^ k) := by
  unfold sig Code at *;bv_decide

private theorem zeroSolo (a : row t) (s : sig h = 0) (n : h ≠ 0)
    (q : sparse (h ^^^ t) ∨ row (h ^^^ t)) : False := by
  unfold sig sparse thin tri row Code Nib at *;bv_decide

/-- A single helper may work with a stage value or a strictly earlier output.
    Also allow the helper to claim any target with its own signature. -/
def soloWith (F : List Gate) (h t : Code) :=
  ∃ x ∈ shortRows, code x = t ∧ ∃ y, easy F y ∧ stamp F y < stamp F x ∧ h ^^^ t = code y
def claims (F : List Gate) (h : Code) :=
  goal.filter (fun t => decide (sig h = sig t ∨ soloWith F h t))

private theorem shape (p : Valid F) (a : ZeroStage F) (s : soloWith F h t) :
    sparse (h ^^^ t) ∨ row (h ^^^ t) := by
  obtain ⟨_,_,_,y,b,_,e⟩ := s
  rw [e]
  exact (clearEasy p a b).imp_right goalRow

private theorem noCycle (p : Valid F) (a : soloWith F h t) (b : soloWith F h u) :
    h ≠ t ^^^ u := by
  obtain ⟨x,m,rfl,y,d,q,k⟩ := a
  obtain ⟨z,r,rfl,w,e,l,j⟩ := b
  intro v
  rcases Nat.le_total (stamp F x) (stamp F z) with c|c
  · exact easyDifferent p r (show y ≠ z by intro a;rw [a] at q;omega) d (by bv_decide)
  exact easyDifferent p m (show w ≠ x by intro a;rw [a] at l;omega) e (by bv_decide)

private theorem different (p : Valid F) (a : ZeroStage F) (n : h ≠ 0)
    (r : t ∈ claims F h) (s : u ∈ claims F h) (d : t ≠ u) :
    sig h = sig t ∨ sig h = sig u := by
  obtain ⟨v,w⟩ := List.mem_filter.mp r
  obtain ⟨k,j⟩ := List.mem_filter.mp s
  rcases of_decide_eq_true w with w|w
  · exact .inl w
  rcases of_decide_eq_true j with j|j
  · exact .inr j
  exact (clash t u h (getRow v) (getRow k) d (noCycle p w j)
    (shape p a w) (shape p a j) n).1

private theorem limits (p : Valid F) (a : ZeroStage F) (n : h ≠ 0) :
    (claims F h).length ≤ if oddKey h then 2 else 1 := by
  have r (x) (m : x ∈ claims F h) := getRow (List.mem_filter.mp m).1
  have d {t u : Code} (m : t ∈ claims F h) (k : u ∈ claims F h) (e : t ≠ u) := different p a n m k e
  have nd : (claims F h).Nodup := List.filter_sublist.nodup (show goal.Nodup by decide)
  generalize claims F h = A at *
  match A with
  | [] | [_] => split <;> simp
  | [x,y] =>
    obtain ⟨u,_⟩ := List.nodup_cons.mp nd
    have j := d (t:=x) (u:=y) (by simp) (by simp) (by simpa using u)
    have w := j.elim (parityRow (r x (by simp))) (parityRow (r y (by simp)))
    rw [if_pos w];simp
  | x::y::z::xs =>
    simp only [List.nodup_cons,List.mem_cons,not_or] at nd
    have mx : x ∈ x::y::z::xs := by simp
    have my : y ∈ x::y::z::xs := by simp
    have mz : z ∈ x::y::z::xs := by simp
    have xy := d mx my nd.1.1
    have yz := d my mz nd.2.1.1
    have xz := d mx mz nd.1.2.1
    have ab := mt (uniqueSig (r x mx) (r y my)) nd.1.1
    have bc := mt (uniqueSig (r y my) (r z mz)) nd.2.1.1
    have ac := mt (uniqueSig (r x mx) (r z mz)) nd.1.2.1
    grind

def provided (F : List Gate) (L : List Code) (t : Code) : Prop :=
  (∃ h ∈ L, soloWith F h t) ∨ (∃ h ∈ L, ∃ k ∈ L, t = h ^^^ k)

theorem noZeroSig (p : Valid F) (a : ZeroStage F) (len : L.length = 4)
    (nz : ∀ x ∈ L, x ≠ 0) (svc : ∀ t ∈ goal, provided F L t)
    (m : z ∈ L) : sig z ≠ 0 := by
  intro zero
  let B := L.erase z
  have lenB : B.length = 3 := by rw [show B = L.erase z by rfl,List.length_erase_of_mem m,len]
  have stay (x) (j : x ∈ L) (n : x ≠ z) : x ∈ B := (List.mem_erase_of_ne n).mpr j
  have cap (x) (j : x ∈ B) := limits p a (nz _ (List.erase_subset j))
  suffices goal.length ≤ 7 by exact (by decide : ¬goal.length ≤ 7) this
  apply paritySeven oddKey (claims F) lenB (by decide) _ cap
  intro t u
  rcases svc t u with ⟨h,k,r⟩|⟨x,b,y,c,rfl⟩
  · have ne : h ≠ z := fun v => zeroSolo (getRow u) (v ▸ zero : sig h = 0) (nz h k) (shape p a r)
    exact .inl ⟨h,stay _ k ne,List.mem_filter.mpr ⟨u,decide_eq_true (.inr r)⟩⟩
  have d := crossKey (getRow u)
  by_cases e : x = z
  · subst x
    have n : y ≠ z := by intro w;subst y;exact d rfl
    exact .inl ⟨y,stay _ c n,List.mem_filter.mpr ⟨u,decide_eq_true (.inl (zeroPair (getRow u) zero))⟩⟩
  by_cases f : y = z
  · subst y
    rw [BitVec.xor_comm] at u ⊢
    exact .inl ⟨x,stay _ b e,List.mem_filter.mpr ⟨u,decide_eq_true (.inl (zeroPair (getRow u) zero))⟩⟩
  exact .inr ⟨x,stay _ b e,y,stay _ c f,d,rfl⟩

end
end MC.Cut.Strip.Fold.Triad.QuietRoutes.ShortCover
