import ArchEdge

namespace MC.Cut.Strip.Fold.Triad.QuietRoutes
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Classical
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
noncomputable section
variable {F : List Gate} {g h : Gate} {a b c : Spot}

/-- A gate returning to the second window from two nonlocal operands. -/
def secondExit (g : Gate) : Prop :=
  val g ∈ primary (col 2) ∧ seeAt 2 g.1 ≠ g.1

private theorem secondUse (p : Valid F) (k : secondExit g) : 2 ∈ usesAt F g := by
  have n : val g ∉ stage F := by
    intro u
    have chk : (primary (col 2)).all (fun x => decide (nib 2 x ≠ 0 ∧ x &&& stripe 2 ≠ x)) := by native_decide
    obtain ⟨a,d⟩ := of_decide_eq_true (List.all_eq_true.mp chk _ k.1)
    exact d ((stageInfo p.fr).2.2.1 _ u 2 (by decide) a)
  have e := Lens.charged (g:=g) (by decide : 2 ∈ positions) (Routes.selected (F:=F) (i:=2) k.1) n
  rw [place,if_neg (by simp [dropHigh])] at e
  exact e

private theorem bothSides (k : secondExit g) :
    rest 2 g.1 ≠ 0 ∧ rest 2 g.1 = rest 2 g.2 := by
  have q := Lens.dest (by decide : 2 ∈ positions) k.1
  have m := k.2
  unfold Flow.rest
  unfold seeAt at q m ⊢
  unfold val at q
  bv_decide

private theorem exitTicket (p : Valid F) (m : g ∈ F) (k : secondExit g) {t : Nat}
    (v : (rest 2 g.1).getLsbD t) : (2,g) ∈ collide F 2 t := by
  have u := restBit.mp v
  rw [(bothSides k).2] at v
  exact List.mem_filter.mpr ⟨localMem.mpr ⟨m,secondUse p k,by rfl,u.1⟩,
    Bool.and_eq_true_iff.mpr ⟨u.2,(restBit.mp v).2⟩⟩

/-- With at most three incoming occurrences and no fork, each bit can
    disappear at most once. This holds even when earlier outputs are reused. -/
private theorem disjointExits (p : Valid F) (nf : ¬Forked F 2)
    (small : (arrivals F 2).length ≤ 3)
    (m : g ∈ F) (k : secondExit g) (n : h ∈ F) (l : secondExit h) (ne : g ≠ h) :
    rest 2 g.1 &&& rest 2 h.1 = 0 := by
  apply Classical.byContradiction
  intro bad
  obtain ⟨t,v⟩ := Trail.bitOf bad
  rw [BitVec.getLsbD_and,Bool.and_eq_true] at v
  have two : 2 ≤ (collide F 2 t).length :=
    subLen (xs:=[(2,g),(2,h)]) (by simp [ne]) (by
      intro y u
      rcases List.mem_cons.mp u with rfl|u
      · exact exitTicket p m k v.1
      rw [List.mem_singleton.mp u]
      exact exitTicket p n l v.2)
  have u := subLen (show (entries F 2 t).Nodup from ((slotsDistinct p).filter _).filter _)
    (show entries F 2 t ⊆ arrivals F 2 from fun _ y => (fromEntry p y).1)
  have := conservation p nf t
  omega

private theorem planeExit (p : Valid F) (e : arrivals F 2 = [a,b,c])
    (z : signal F a ^^^ signal F b ^^^ signal F c = 0)
    (m : g ∈ F) (k : secondExit g) :
    plane (signal F a) (signal F b) (rest 2 g.1) := by
  have s := Portals.span p (r:=2) (planeSpace (signal F a) (signal F b)) (by
    intro w t
    simp only [e,List.mem_cons,List.not_mem_nil,or_false] at t
    rcases t with rfl|rfl|rfl
    · exact .inr (.inl rfl)
    · exact .inr (.inr (.inl rfl))
    exact .inr (.inr (.inr (by bv_decide))))
  obtain ⟨u,v⟩ := p.closed g m 2 (by decide) (Routes.selected (F:=F) (i:=2) k.1)
  obtain ⟨l,r⟩ := Flow.parents p m
  by_cases i : g.1 ∈ stage F
  · rw [(bothSides k).2]
    apply s _ (by decide : 2 ∈ positions) (by decide) _ r v
    intro j
    have d := stageDisjoint p m (secondUse p k) i j
    obtain ⟨nz,eq⟩ := bothSides k
    unfold Flow.rest seeAt at nz eq
    bv_decide
  exact s _ (by decide : 2 ∈ positions) (by decide) _ l u i

private theorem planeClash {A B X Y Z : Mask}
    (x : plane A B X) (y : plane A B Y) (z : plane A B Z)
    (u : X ≠ 0) (v : Y ≠ 0) (w : Z ≠ 0)
    (d : X &&& Y = 0) (f : X &&& Z = 0) (k : Y &&& Z = 0) : False := by
  have a : X ≠ Y := by intro e; subst Y; simp at d; exact u d
  have b : X ≠ Z := by intro e; subst Z; simp at f; exact u f
  have c : Y ≠ Z := by intro e; subst Z; simp at k; exact v k
  have eq : X ^^^ Y = Z := by
    have e1 : A ^^^ (A ^^^ B) = B := by bv_decide
    have e2 : B ^^^ (A ^^^ B) = A := by bv_decide
    have e3 : B ^^^ A = A ^^^ B := BitVec.xor_comm ..
    have e4 : (A ^^^ B) ^^^ A = B := by bv_decide
    have e5 : (A ^^^ B) ^^^ B = A := by bv_decide
    unfold plane at x y z
    grind
  clear x y z
  bv_decide

/-- The three arrival masks generate at most a plane. Nonempty disjoint
    supports are independent, so three different exits cannot all fit. -/
theorem triangleTwoExits (p : Valid F) (nf : ¬Forked F 2) (e : arrivals F 2 = [a,b,c])
    (z : signal F a ^^^ signal F b ^^^ signal F c = 0) :
    (F.filter (fun g => decide (secondExit g))).length ≤ 2 := by
  let L := F.filter (fun g => decide (secondExit g))
  have nd : L.Nodup := (gatesND p.fr).filter _
  have prop (j) (h : j ∈ L) : j ∈ F ∧ secondExit j := by simpa [L] using h
  change L.length ≤ 2
  have cap : (arrivals F 2).length ≤ 3 := by simp [e]
  match L with
  | [] | [_] | [_,_] => simp
  | g::h::j::_ =>
    obtain ⟨mg,kg⟩ := prop g (by simp)
    obtain ⟨mh,kh⟩ := prop h (by simp)
    obtain ⟨mj,kj⟩ := prop j (by simp)
    obtain ⟨a1,nd⟩ := List.nodup_cons.mp nd
    have a2 := (List.nodup_cons.mp nd).1
    have gh : g ≠ h := fun w => a1 (by rw [w];simp)
    have gj : g ≠ j := fun w => a1 (by rw [w];simp)
    have hj : h ≠ j := fun w => a2 (by rw [w];simp)
    exact False.elim (planeClash (planeExit p e z mg kg) (planeExit p e z mh kh)
      (planeExit p e z mj kj) (bothSides kg).1 (bothSides kh).1 (bothSides kj).1
      (disjointExits p nf cap mg kg mh kh gh) (disjointExits p nf cap mg kg mj kj gj)
      (disjointExits p nf cap mh kh mj kj hj))

theorem triangleImpossible (p : Valid F) (nf : ¬Forked F 2) (e : arrivals F 2 = [a,b,c])
    (z : signal F a ^^^ signal F b ^^^ signal F c = 0)
    (off : ∀ g ∈ F, val g ∈ primary (col 2) → seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2) :
    False := by
  have t := triangleTwoExits p nf e z
  have req : (primary (col 2)).all (fun x => decide (x ∈ outputs ∧ x ∉ inputs)) := by native_decide
  have sub : primary (col 2) ⊆ (F.filter (fun g => decide (secondExit g))).map val := by
    intro x u
    obtain ⟨a,d⟩ := of_decide_eq_true (List.all_eq_true.mp req _ u)
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp ((List.mem_append.mp (p.ok.2 _ a)).resolve_right d)
    exact List.mem_map_of_mem (List.mem_filter.mpr ⟨m,decide_eq_true ⟨u,(off g m u).1⟩⟩)
  have j := subLen (show (primary (col 2)).Nodup by decide) sub
  rw [List.length_map,show (primary (col 2)).length = 4 by decide] at j
  omega

theorem noTriangle2 (p : Valid F) (t : Bridge.Triangle F 2)
    (off : ∀ g ∈ F, val g ∈ primary (col 2) → seeAt 2 g.1 ≠ g.1 ∧ seeAt 2 g.2 ≠ g.2) :
    False := by
  obtain ⟨_,_,nf,a,b,c,e,z⟩ := t
  exact triangleImpossible p nf e z off

#print axioms noTriangle2
end
end MC.Cut.Strip.Fold.Triad.QuietRoutes
