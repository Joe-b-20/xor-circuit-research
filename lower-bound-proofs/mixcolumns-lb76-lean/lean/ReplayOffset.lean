import ReplayShift
namespace MC.Cut.Strip.Replay
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}

def options : List Nib := [0,1,2,4,8]

def offsetTest (i : Nat) (u v a : Nib) : Bool :=
  let G := joint i (u ^^^ a) (v ^^^ a)
  G.length ≤ 2 && ((0:Mask)::inputs).contains (spread i a) && decide (Clear (spread i a)) &&
    (G.map val ++ (0::inputs)).contains (spread i u ^^^ spread i a) &&
    (G.map val ++ (0::inputs)).contains (spread i v ^^^ spread i a)

/-- An offset that is zero or one raw bit suffices, on every stripe
except the two receiving stripes. -/
theorem offsetTable : ∀ i ∈ positions, i ≠ 1 → i ≠ 4 → ∀ u v : Nib,
    options.any (offsetTest i u v) := by native_decide

theorem twoProgram (s : i ∈ positions) (u : i ≠ 1) (v : i ≠ 4)
    (a : x &&& stripe i = x) (c : y &&& stripe i = y) :
    ∃ A ∈ (0:Mask)::inputs, Clear A ∧ ∃ G : List Gate, readyList (0::inputs) G ∧
    G.length ≤ 2 ∧ x ^^^ A ∈ G.map val ++ (0::inputs) ∧ y ^^^ A ∈ G.map val ++ (0::inputs) := by
  obtain ⟨b,_,z⟩ := List.any_eq_true.mp (offsetTable _ s u v (nib i x) (nib i y))
  simp only [offsetTest,Bool.and_eq_true,decide_eq_true_eq,List.contains_iff_mem,
    spreadEq s a,spreadEq s c] at z
  obtain ⟨⟨⟨⟨l,m⟩,n⟩,d⟩,e⟩ := z
  exact ⟨_,m,n,_,(jointCheck i s (nib i x ^^^ b) (nib i y ^^^ b)).1,l,d,e⟩

def Common (l : Nat) (I : Word) := ∀ x ∈ I, x &&& stripe l = x

theorem pairCover (n : I.length ≤ 2) (u : Common i I) :
    ∃ x y : Mask, I ⊆ [x,y] ∧ x &&& stripe i = x ∧ y &&& stripe i = y := by
  revert n u
  match I with
  | [] => exact fun _ _ => ⟨0,0,by simp⟩
  | [x] => exact fun _ v => ⟨x,x,by simp,v x (by simp),v x (by simp)⟩
  | [x,y] => exact fun _ v => ⟨x,y,List.Subset.refl _,v x (by simp),v y (by simp)⟩
  | _::_::_::_ => intro n;simp at n

theorem sameStripe86 (q : Exact F T r) (l : TreeLaw F T h k)
    (s : i ∈ positions) (u : i ≠ 1) (v : i ≠ 4) (a : Common i (limits F T)) :
    86 + Routes.absent F ≤ F.length := by
  obtain ⟨x,y,c,m,n⟩ := pairCover (atMostTwo q l) a
  obtain ⟨A,w,d,G,e,j,mx,my⟩ := twoProgram s u v m n
  obtain ⟨P,b,z⟩ := beginBuild q.valid
  have t0 : (0:Mask)::inputs ⊆ top P := fun _ h =>
    List.mem_cons.mpr ((List.mem_cons.mp h).imp_right fun a => (stageInfo b.fr).1 a)
  obtain ⟨Q,f,_,o,y1⟩ := runList b t0 e
  have r1 : Bridges F Q.root T A := by
    intro p h
    rcases List.mem_cons.mp (c h) with rfl|r
    · exact o mx
    rw [List.mem_singleton.mp r];exact o my
  have free : A ∈ (0:Mask)::stage F := List.mem_cons.mpr ((List.mem_cons.mp w).imp_right
    fun h => (stageInfo q.valid.fr).1 h)
  obtain ⟨t,w1⟩ := bitOf q.nz
  have f2 : kept Q.root ≤ kept F + 2 := by unfold Bundle.totalCost at *;omega
  have := shiftBound q w1 free (isSafe d) f.wf f.fr f.cover r1 f2
  omega

theorem exceptThree86 (q : Exact F T r) (l : TreeLaw F T h k) (w : T.getLsbD t)
    (a : ¬splitWindows r t) : 86 + Routes.absent F ≤ F.length := by
  by_cases d : 4 < repeats F
  · obtain ⟨i,s,n1,n4,m⟩ := oneClearStripe q w (Nat.lt_of_lt_of_le d (Echo.repeatBound q w)) a
    exact sameStripe86 q l s n1 n4 m
  have := Routes.balance F
  by_cases m : 0 < repeats F
  · have := Lens.ninety q.valid m;omega
  have := Routes.route88 q.valid;omega

theorem everyOffset (q : Exact F T r) (s : F.length ≤ 87) (w : T.getLsbD t)
    (A : Mask) (a : A ∈ (0:Mask)::stage F) (v : Safe F whole t A) :
    ∃ x ∈ limits F T, x ^^^ A ∉ (0:Mask)::stage F := by
  apply Classical.byContradiction;intro n
  have k : Bridges F F T A := fun x m => Classical.byContradiction fun z => n ⟨x,m,z⟩
  have := freeShift q w a v k
  omega

end
end MC.Cut.Strip.Replay
