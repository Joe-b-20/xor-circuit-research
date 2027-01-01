import GapRank
namespace MC.Bridge
open MC.Short MC.Sharing MC.Reverse MC.Ten MC.Peak MC.Distance MC.Innovations
noncomputable section
open Classical
set_option maxHeartbeats 4800000
variable {gs : List Gate} {x y z h i a e : Mask} {g : Gate} {L : Word}

/-- A long label can receive a different value from each of its contacts. -/
def asks (e h : Mask) := shade h ^^^ shade (h ^^^ e)
def At (gs : List Gate) (e h : Mask) :=
  h ∈ shadow gs ∧ Touch gs (core true) h e
def Fits (gs : List Gate) (e : Mask) (L : Word) :=
  ∀ h, At gs e h → ∀ i, At gs e i → asks e h ^^^ asks e i ∈ sums L

def first (gs : List Gate) (e : Mask) :=
  if k : ∃ h, At gs e h then asks e k.choose else 0
def paint (gs : List Gate) (x : Mask) := if x ∈ far gs then first gs x else shade x
def cost (gs : List Gate) (g : Gate) := xx ((eqn g).map (paint gs))

theorem agrees (o : oddMask x = true ∨ Near x 4) : paint gs x = shade x := by
  have n : x ∉ far gs := fun i => o.elim (by have := (away i).1; simp [this]) (away i).2.1
  exact if_neg n

theorem paidForm (p : (eqn g).Perm [x,y,z]) :
    cost gs g = paint gs x ^^^ (paint gs y ^^^ paint gs z) := by
  rw [cost,xx_perm (p.map (paint gs))];simp [xx]

theorem free (p : (eqn g).Perm [h,a,e]) (o : oddMask h = true)
    (ma : a ∈ core true) (ne : Near e 4) : cost gs g = 0 := by
  have nh : Near h 5 := (eqn_xor p).symm ▸ (atom ma).add ne
  rw [paidForm p,agrees (.inl o),agrees (.inl (boundary_odd true _ ma)),agrees (.inr ne)]
  exact (chargeForm p).symm.trans (quiet p nh (atom ma) ne (by decide) (by decide) (by decide) (by decide))

theorem mixedPay (wf : wellFormed gs) (m : g ∈ gs) (d : Mixed true g h e)
    (f : ∀ z ∈ far gs, Fits gs z L) : cost gs g ∈ sums L := by
  obtain ⟨_,oh,oe,a,ma,p⟩ := d
  by_cases n : Near e 4
  · rw [free p oh ma n];exact zero _
  have t := eqn_xor p
  have w := allWires wf m
  have j : h ∈ shadow gs :=
    (oddCase (w (p.mem_iff.mpr (by simp))) oh).resolve_left fun b =>
      n ((show e = a ^^^ h by bv_decide).symm ▸ (atom ma).add b)
  have d : e ∈ far gs := by
    have k : e ∉ listed true gs := fun i => n ((pair i).le (by decide))
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨evenMem true
      (w (p.mem_iff.mpr (by simp))) oe,by simp [k]⟩,by simp [n]⟩
  have u : At gs e h := ⟨j,a,ma,g,m,p⟩
  have v : ∃ i, At gs e i := ⟨h,u⟩
  have s : paint gs e = asks e v.choose := by rw [paint,if_pos d,first,dif_pos v]
  rw [paidForm p,agrees (.inl oh),agrees (.inl (boundary_odd true _ ma)),s,← BitVec.xor_assoc]
  have k : shade h ^^^ shade a = asks e h := by rw [asks,show h ^^^ e = a by bv_decide]
  rw [k]
  exact f e d h u _ v.choose_spec

theorem rankPaint (ok : Run true gs) (pay : ∀ g ∈ gs, cost gs g ∈ sums L) : 3 ≤ L.length := by
  have flow (G : List Gate) (s : G ⊆ gs) (w : wellFormed G) :
      ∀ x ∈ wires G, paint gs x ∈ sums L := by
    induction G with
    | nil =>
      intro x i
      rw [agrees (.inl (boundary_odd true x (List.mem_append.mpr (.inl i)))),seen (i:=1) (atoms.1 x i) (by decide)];exact zero _
    | cons g G ih =>
      obtain ⟨⟨a,b⟩,k⟩ := wf_cons.mp w
      obtain ⟨m,n⟩ := List.cons_subset.mp s
      specialize ih n k
      intro x i
      rcases List.mem_cons.mp i with rfl|i
      · have p := pay g m
        simp only [cost,eqn,xx,List.map_cons,List.map_nil,List.foldr_cons,List.foldr_nil,
          BitVec.xor_zero] at p
        have r := add (ih _ b) (add (ih _ a) p)
        rwa [← BitVec.xor_assoc (paint gs g.1) (paint gs g.1),BitVec.xor_self,BitVec.zero_xor,
          ← BitVec.xor_assoc (paint gs g.2) (paint gs g.2),BitVec.xor_self,BitVec.zero_xor] at r
      exact ih _ i
  let V : Word := [32,96,128]
  have k : sums V ⊆ sums L := by
    apply included
    intro v m
    obtain ⟨x,i,a⟩ := atoms.2.2 _ m
    rw [← seen (i:=1) a (by decide)]
    rw [← agrees (gs:=gs) (.inl (boundary_odd true x i))]
    exact flow gs (List.Subset.refl _) ok.1 x (ok.2 i)
  have h := subLen (show (sums V).Nodup by decide +kernel) k
  rw [sumsize,sumsize] at h
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp h

def b (gs : List Gate) := Y gs + HH true gs

/-- Recolor each far label by one request at that label. Only differences
of requests, plus paid equations, can contribute to the projection. -/
theorem funding (ok : Run true gs) (f : ∀ e ∈ far gs, Fits gs e L) :
    3 ≤ b gs + (L.length : Int) := by
  let K := (Dense.paidGates true gs).map (cost gs)
  have k : 3 ≤ (K ++ L).length := by
    apply rankPaint ok
    intro g mg
    by_cases a : 1 ≤ Dense.tax true g
    · exact memberSum (List.mem_append.mpr (.inl (List.mem_map.mpr
        ⟨g,List.mem_filter.mpr ⟨mg,decide_eq_true a⟩,rfl⟩)))
    by_cases u : bb true g = true
    · obtain ⟨x,mx,y,my,z,mz,p⟩ := Dense.boundaryEq mg u
      rw [free p (boundary_odd true _ mx) my ((pair mz).le (by decide))]
      exact zero _
    obtain ⟨_,_,p⟩ := (mixed_or_paid true g).resolve_left (by
      simp [counted,u];unfold Dense.tax at a;omega)
    exact Dense.appR _ _ (mixedPay ok.1 mg p f)
  rw [List.length_append,show K.length = (Dense.paidGates true gs).length from List.length_map _] at k
  have := Dense.paidCost true gs
  unfold b;omega

theorem touch (p : At gs e h) :
    ∃ a ∈ core true, h = a ^^^ e ∧ asks e h = shade h ^^^ shade a := by
  obtain ⟨_,a,u,_,_,q⟩ := p
  have t := eqn_xor q
  exact ⟨a,u,t,by rw [asks,show h ^^^ e = a by bv_decide]⟩

theorem requestPair (p : At gs e h) (q : At gs e i) :
    Near (h ^^^ i) 2 ∧ asks e h ^^^ asks e i = debt h i := by
  obtain ⟨a,ma,u,r⟩ := touch p
  obtain ⟨c,mc,v,s⟩ := touch q
  have w : a ^^^ c = h ^^^ i := by bv_decide
  have z : Near (h ^^^ i) 2 := w ▸ (atom ma).add (atom mc)
  have k := smallLaw (atom ma) (atom mc) z (by decide) (by decide) (by decide) (by decide) w
  exact ⟨z,by rw [r,s,debt,← k];ac_rfl⟩

theorem debtTriangle (p : Near (x ^^^ y) 2) (q : Near (y ^^^ z) 2)
    (r : Near (x ^^^ z) 2) : debt x y ^^^ debt y z = debt x z := by
  have w := smallLaw p q r (by decide) (by decide) (by decide) (by decide) (by bv_decide)
  unfold debt;rw [← w];bv_decide

end
#print axioms MC.Bridge.funding
end MC.Bridge
