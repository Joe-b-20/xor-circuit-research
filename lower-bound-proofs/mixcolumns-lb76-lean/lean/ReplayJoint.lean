import ReplayBound
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

/-- A chronological stage-only program. Zero is a free placeholder,
eliminated by Build.extendBase. -/
def readyList (I : Word) : List Gate → Bool
  | [] => true
  | g::G => I.contains g.1 && I.contains g.2 && singleLane (val g) &&
    readyList (val g::I) G

theorem runList (b : Build F P) (a : I ⊆ top P) (w : readyList I G) :
    ∃ Q, Build F Q ∧ top P ⊆ top Q ∧ G.map val ++ I ⊆ top Q ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + G.length := by
  induction G generalizing I P with
  | nil => exact ⟨P,b,List.Subset.refl _,a,by simp⟩
  | cons g G ih =>
    simp only [readyList,Bool.and_eq_true,List.contains_iff_mem] at w
    obtain ⟨⟨⟨l,r⟩,s⟩,u⟩ := w
    obtain ⟨R,d,e,v,t⟩ := b.extendBase (a l) (a r) s
    have k : val g::I ⊆ top R := List.cons_subset.mpr ⟨v,fun _ m => e.base (a m)⟩
    obtain ⟨Q,c,h,o,f⟩ := ih d k u
    refine ⟨Q,c,fun _ m => h (e.base m),?_,by rw [List.length_cons];omega⟩
    intro x m
    rw [List.map_cons,List.cons_append] at m
    rcases List.mem_cons.mp m with rfl|m
    · exact h v
    exact o (List.mem_append.mpr ((List.mem_append.mp m).imp_right
      fun n => List.mem_cons_of_mem _ n))

def atoms (i : Nat) (u : Nib) :=
  ((List.range 4).filter (fun c => u.getLsbD c)).map (fun c => bitAt c i)

def spread (i : Nat) (u : Nib) : Mask :=
  (atoms i u).foldr (fun a b => a ^^^ b) 0

def combine : Word → List Gate
  | [] => []
  | x::L => combine L ++ (if L.isEmpty then [] else [(x,L.foldr (fun a b => a ^^^ b) 0)])

def attach (x y : Mask) : List Gate := if x == 0 || y == 0 then [] else [(x,y)]

/-- Compute the intersection once, then the two differences. -/
def joint (i : Nat) (u v : Nib) : List Gate :=
  let a := u &&& v
  let b := u ^^^ a
  let c := v ^^^ a
  combine (atoms i a) ++ combine (atoms i b) ++ combine (atoms i c) ++
    attach (spread i a) (spread i b) ++ attach (spread i a) (spread i c)

theorem spreadEq (s : i ∈ positions) (a : x &&& stripe i = x) :
    spread i (nib i x) = x := by
  have h : ∀ j ∈ positions, ∀ u : Nib,
      spread j u &&& stripe j = spread j u ∧ nib j (spread j u) = u := by native_decide
  obtain ⟨e,l⟩ := h i s (nib i x)
  exact e.symm.trans ((MC.Cut.extract i s _ _ l).trans a)

theorem jointCheck :
    ∀ i ∈ positions, ∀ u v : Nib, let G := joint i u v
      readyList (0::inputs) G ∧ G.length ≤ 3 ∧
      (G.map val ++ (0::inputs)).contains (spread i u) ∧
      (G.map val ++ (0::inputs)).contains (spread i v) := by native_decide

theorem pairSupply (b : Build F P) (s : i ∈ positions)
    (a : x &&& stripe i = x) (c : y &&& stripe i = y) :
    ∃ Q, Build F Q ∧ x ∈ top Q ∧ y ∈ top Q ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + 3 := by
  obtain ⟨h,l,u,v⟩ := jointCheck i s (nib i x) (nib i y)
  rw [spreadEq s a] at u
  rw [spreadEq s c] at v
  have e : (0:Mask)::inputs ⊆ top P := fun _ m =>
    List.mem_cons.mpr ((List.mem_cons.mp m).imp_right fun n => (stageInfo b.fr).1 n)
  obtain ⟨Q,d,_,o,f⟩ := runList b e h
  exact ⟨Q,d,o (List.contains_iff_mem.mp u),o (List.contains_iff_mem.mp v),by omega⟩

def Together (I : Word) :=
  ∃ i ∈ positions, ∀ x ∈ I, x &&& stripe i = x

theorem supplyThree (p : Valid F) (n : I.length ≤ 2) (u : Together I) :
    ∃ H, wellFormed H ∧ Fresh H ∧ stage F ⊆ stage H ∧ I ⊆ (0:Mask)::stage H ∧
      kept H ≤ kept F + 3 := by
  obtain ⟨i,s,v⟩ := u
  have e : ∃ x y : Mask, I ⊆ [x,y] ∧ x &&& stripe i = x ∧ y &&& stripe i = y := by
    revert n v
    match I with
    | [] => intro n v;exact ⟨0,0,by simp⟩
    | [x] => intro n v;exact ⟨x,x,by simp, v x (by simp), v x (by simp)⟩
    | [x,y] => intro n v;exact ⟨x,y,List.Subset.refl _,v x (by simp),v y (by simp)⟩
    | _::_::_::_ => intro n; simp at n
  obtain ⟨x,y,l,h,k⟩ := e
  obtain ⟨P,b,z⟩ := beginBuild p
  obtain ⟨Q,d,a,c,w⟩ := pairSupply b s h k
  have q : [x,y] ⊆ top Q := by simp [a,c]
  exact ⟨Q.root,d.wf,d.fr,d.cover,fun _ m => q (l m),by unfold Bundle.totalCost at *;omega⟩

theorem sameStripe85 (q : Exact F T r) (l : TreeLaw F T h k) (u : Together (limits F T)) :
    85 + Routes.absent F ≤ F.length := by
  obtain ⟨H,w,f,v,c,d⟩ := supplyThree q.valid (atMostTwo q l) u
  have := tipPrice q w f v c d
  omega

end
end MC.Cut.Strip.Replay
