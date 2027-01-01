import ChainPorts
namespace MC.Cut.Strip.Fold.Triad.Core
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Classical
set_option maxHeartbeats 7000000
set_option maxRecDepth 16000
noncomputable section
variable {F G : List Gate} {g h : Gate} {i j t s k u v r : Nat} {x y z X Y Z : Mask}
variable {L H A J : List Gate} {P Q : Bundle.Plan} {B : Nat → Bool}
variable {M : Mask} {a b c : Gate}
theorem payList (p : Least F) (q : r ∈ blocks) (s : 0 < bridges F (singleBlock r))
    (f : Mask → Mask) (lin : ∀ x y, f (x ^^^ y) = f x ^^^ f y)
    (fix : ∀ x, target (singleBlock r) x → f x = x)
    (pay : List Gate) (ok : containsAll (0 :: stage F) pay)
    (src : ∀ x, port F (singleBlock r) x → f x ∈ pay.map val ++ 0 :: stage F)
    (goal : ∀ x, target (singleBlock r) x → x ∈ free F (singleBlock r) →
       x ∈ pay.map val ++ 0 :: stage F)
        : (remnant F (singleBlock r)).length <
      ((remnant F (singleBlock r)).filter
        (liveImage (pay.map val ++ 0 :: stage F) f)).length + pay.length := by
  let B := singleBlock r
  let D := pay.map val ++ (0:Mask) :: stage F
  let K := (remnant F B).filter (liveImage D f)
  let R := K.map (relabel f)
  let A := R ++ pay
  obtain ⟨run,t⟩ := (residualExact (F:=F) ⟨p.valid.ok,p.shortest⟩ B).1
  obtain ⟨v,m⟩ := transferImage run (f:=f) (T:=D)
    (fun g n x b a => src x ⟨b,g,n,a⟩) (fun g _ => lin _ _)
  have readyA : containsAll (0 :: stage F) A := by
    exact ready ok v
  have off : Offers F B (fun _ => A) := by
    intro i _ e
    refine ⟨readyA,?_⟩
    intro j u b x d
    have dest : target B x := ⟨j,u,by rw [b];exact e,d⟩
    unfold A
    rw [List.map_append,List.append_assoc]
    rcases List.mem_append.mp (t j u (by rw [b]; exact e) d) with l|l
    · have h := m _ l
      rw [fix x dest] at h
      exact h
    exact List.mem_append.mpr (.inr (goal _ dest l))
  have z := strictCost p off (coupledOfBridge s)
  have y : blocks.filter B = [r] :=
    (show ∀ i ∈ blocks, blocks.filter (singleBlock i) = [i] by native_decide) r q
  rw [bill,y,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero] at z
  have u := splitLength F B
  unfold A R alone at z
  rw [List.length_append,List.length_map] at z
  change (remnant F B).length < K.length + pay.length
  omega

/-- The last crossing mask can be read at most once in the exclusive part.
    Erasing it costs two XORs, paid by its lost readers. -/
theorem chainReader (p : Least F) (q : r ∈ blocks) (w : Window (singleBlock r) M)
    (e : F.filter (across F whole (singleBlock r)) = [c,b,a])
    (d : ForcedChain F (singleBlock r) M a b c) :
    ∃ g : Gate, (g ∈ remnant F (singleBlock r) ∧ (val c = g.1 ∨ val c = g.2)) ∧
       ∀ h : Gate, (h ∈ remnant F (singleBlock r) ∧ (val c = h.1 ∨ val c = h.2)) → h = g := by
  let B := singleBlock r
  let t := exterior M (val a)
  obtain ⟨u,j,t',k,eq,mu,_,mt,_⟩ := d.mix
  obtain ⟨x,sx,hx,_⟩ := d.next
  obtain ⟨y,sy,hy,_⟩ := d.link
  have au : t ^^^ val a = u := by unfold t exterior;rw [eq.eq];bv_decide
  have cb : val c = val b ^^^ y := hy.eq
  have ba : val b = val a ^^^ x := hx.eq
  have tc : t ^^^ val c = (u ^^^ x) ^^^ y := by bv_decide
  let P : List Gate := [(u ^^^ x,y),(u,x)]
  have ok : containsAll (0 :: stage F) P := by
    refine ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ sy),
      List.mem_cons_of_mem _ j,List.mem_cons_of_mem _ sx,trivial⟩
  obtain ⟨i,o,bad⟩ := bitOff (M:=M) d.same.1 (by unfold exterior;bv_decide)
  let f := shearAt i (val c)
  let D := P.map val ++ (0:Mask) :: stage F
  have fix (v) (h : v &&& M = v) : f v = v := shearFixed bad h _
  have kill : f (val c) = 0 := by
    have v : (exterior M (val c)).getLsbD i := d.same.2.2.symm ▸ o
    simp [exterior,bad] at v
    unfold f;rw [shearAt,if_pos v];bv_decide
  obtain ⟨z,cl⟩ := chainPorts p q w e d
  have source (v) (h : port F B v) : f v ∈ D := by
    by_cases n : v &&& M = v
    · have m : v ∈ 0 :: stage F := by
        apply Classical.byContradiction;intro ul
        obtain ⟨g,o,rfl,u⟩ := sharedSource p B v h.1 h.2 ul
        have s : g ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨o,u⟩
        have ext : exterior M (val g) = t := by
          simp only [List.mem_cons,List.not_mem_nil,or_false] at s
          rcases s with rfl|rfl|rfl
          · exact d.same.2.2
          · exact d.same.2.1
          rfl
        exact d.same.1 (ext.symm.trans (by unfold exterior;rw [n];bv_decide))
      rw [fix v n];exact List.mem_append.mpr (.inr m)
    rcases cl v h n with l|l
    · rw [l,kill];exact List.mem_append.mpr (.inr List.mem_cons_self)
    rw [l];unfold f;rw [shearAt,if_pos o]
    exact List.mem_cons.mpr (.inl tc)
  have goal (v) (h : target B v) (m : v ∈ free F B) : v ∈ D := by
    by_cases n : v ∈ 0 :: stage F
    · exact List.mem_append.mpr (.inr n)
    obtain ⟨g,o,rfl,u⟩ := acrossGoal p.valid h m n
    have s : g ∈ [c,b,a] := e ▸ List.mem_filter.mpr ⟨o,u⟩
    have ext : exterior M (val g) = t := by
      simp only [List.mem_cons,List.not_mem_nil,or_false] at s
      rcases s with rfl|rfl|rfl
      · exact d.same.2.2
      · exact d.same.2.1
      rfl
    exact (d.same.1 (ext.symm.trans (by unfold exterior;rw [w.outputs _ h];bv_decide))).elim
  have l := payList p q (by simp [bridges,e]) f (shearAdd _ _) (fun _ h => fix _ (w.outputs _ h)) P ok source goal
  let S := remnant F B
  let good := liveImage D f
  let drop := S.filter (fun g => !good g)
  have part : (S.filter good).length + drop.length = S.length := by
    unfold drop
    generalize S = R
    induction R with
    | nil => simp
    | cons g R ih =>
      rw [List.filter_cons,List.filter_cons]
      cases he : good g <;> simp <;> omega
  change S.length < (S.filter good).length + 2 at l
  have caseOf (g) (m : g ∈ S) (v : val c = g.1 ∨ val c = g.2) : g ∈ drop := by
    refine List.mem_filter.mpr ⟨m,?_⟩
    rw [Bool.not_eq_true'];apply Bool.eq_false_iff.mpr
    intro t
    obtain ⟨j,k,_⟩ := of_decide_eq_true t
    rcases v with v|v
    · exact j (by rw [←v];exact kill)
    exact k (by rw [←v];exact kill)
  obtain ⟨g,m,v⟩ := z.2
  refine ⟨g,⟨m,v⟩,?_⟩
  rintro h ⟨n,d⟩
  apply Classical.byContradiction;intro ne
  have a := caseOf g m v
  have b := caseOf h n d
  have t : 2 ≤ drop.length := subLen (xs:=[h,g]) (by simp [ne]) (by simp [a,b])
  omega
#print axioms chainReader
end
end MC.Cut.Strip.Fold.Triad.Core
