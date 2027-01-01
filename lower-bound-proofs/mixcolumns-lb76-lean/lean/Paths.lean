import Marker

/-! In the bipartite graph of helper / missing-label incidences, an outside
label can link to at most three members of one helper block. The proof
uses perturbations of the original gates, even when boundary terms cancel. -/
namespace MC.Sharing
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000

def slots (tr : Bool) (x : Mask) : List Word :=
  (((table (core tr))[x]?).getD []) ++ if x ∈ core tr then [[x]] else []

private theorem separated (tr : Bool) :
    (let tbl := table (core tr); (core tr).all (fun x => (tbl[x]?).isNone)) = true := by
  cases tr <;> native_decide

theorem slots_le (tr : Bool) (x : Mask) : (slots tr x).length ≤ 3 := by
  by_cases hx : x ∈ core tr
  · have ex := List.all_eq_true.mp (separated tr) x hx
    simp only [Option.isNone_iff_eq_none] at ex
    simp [slots,ex,hx]
  · simpa [slots,hx] using multiplicity tr x

private theorem lt_or_gt_of_ne {x y : Mask} (h : x ≠ y) : x < y ∨ y < x := by
  rcases BitVec.lt_trichotomy x y with a | b | c
  · exact .inl a
  · exact False.elim (h b)
  · exact .inr c

private theorem slot_of_three {tr : Bool} {a b c : Mask}
    (ha : a ∈ core tr) (hb : b ∈ core tr) (hc : c ∈ core tr) :
    ∃ t ∈ slots tr (a ^^^ b ^^^ c), ∀ f, parity f t = parity f [a,b,c] := by
  by_cases ab : a = b
  · subst b
    exact ⟨[c],by simp [slots,hc],by intro f; simp [parity]⟩
  by_cases bc : b = c
  · subst c
    exact ⟨[a],by simp [slots,BitVec.xor_assoc,ha],by intro f; simp [parity]⟩
  by_cases ac : a = c
  · subst c
    exact ⟨[b],by simp [slots,BitVec.xor_comm a b,BitVec.xor_assoc,hb],
      by intro f; simp [parity,Bool.xor_comm (f b) (f a)]⟩
  have sorted (x y z : Mask) (hx : x ∈ core tr) (hy : y ∈ core tr) (hz : z ∈ core tr)
      (xy : x < y) (yz : y < z) (p : [x,y,z].Perm [a,b,c]) :
      ∃ t ∈ slots tr (a ^^^ b ^^^ c), ∀ f, parity f t = parity f [a,b,c] := by
    have eq := xx_perm p
    simp only [xx,List.foldr_cons,List.foldr_nil,BitVec.xor_zero,← BitVec.xor_assoc] at eq
    exact ⟨[x,y,z],List.mem_append.mpr (.inl (table_spec.mpr
      ⟨x,hx,y,hy,z,hz,xy,yz,eq.symm,rfl⟩)),parity_perm p⟩
  rcases lt_or_gt_of_ne ab with h | h
  · rcases lt_or_gt_of_ne bc with g | g
    · exact sorted a b c ha hb hc h g (.refl _)
    · rcases lt_or_gt_of_ne ac with k | k
      · exact sorted a c b ha hc hb k g (.cons _ (.swap _ _ _))
      · exact sorted c a b hc ha hb k h ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))
  · rcases lt_or_gt_of_ne ac with k | k
    · exact sorted b a c hb ha hc h k (.swap _ _ _)
    · rcases lt_or_gt_of_ne bc with g | g
      · exact sorted b c a hb hc ha g k ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))
      · exact sorted c b a hc hb ha g h ((List.Perm.swap _ _ _).trans
          ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))

/-- A path h--l--v--m with each incidence witnessed by an actual gate. -/
def Via (gs : List Gate) (B H : Word) (h m l : Mask) : Prop :=
  Missing gs B H l ∧ ∃ v ∈ H, v ≠ h ∧ ∃ a ∈ B, ∃ b ∈ B, ∃ c ∈ B,
    Meets gs h a l ∧ Meets gs v b l ∧ Meets gs v c m

private theorem evaluate_mark {gs : List Gate} {B H : Word} {h p u a l : Mask}
    (dis : ∀ x ∈ H, x ∉ B) (hh : h ∈ H) (hu : u ∈ H) (ha : a ∈ B)
    (mp : Missing gs B H p) (ml : Missing gs B H l)
    (g : Meets gs u a l) {f : Mask → Bool}
    (hf : ∀ k ∈ gs, parity f (eqn k) = mark p h (eqn k)) :
    (f u ^^ (f a ^^ f l)) = (decide (p=l) && decide (h=u)) := by
  obtain ⟨k,hk,eq⟩ := g
  have aux := hf k hk
  have mm : mark p h (eqn k) = mark p h [u,a,l] := by
    apply Bool.eq_iff_iff.mpr
    simp only [mark,Bool.and_eq_true,List.contains_iff_mem,eq.mem_iff]
  have pu : p ≠ u := fun e => mp.2.1 (e ▸ hu)
  have pa : p ≠ a := fun e => mp.1 (e ▸ ha)
  have ah : h ≠ a := fun e => dis _ hh (e ▸ ha)
  have lh : h ≠ l := fun e => ml.2.1 (e ▸ hh)
  rw [parity_perm eq,mm] at aux
  simpa [parity,mark,pu,pa,ah,lh] using aux

private theorem bool_step (h m l v a b c k : Bool)
    (x : (h ^^ (a ^^ l)) = k) (y : v = (b ^^ l))
    (z : v = (c ^^ m)) :
    (a ^^ (b ^^ c)) = ((h ^^ m) ^^ k) := by
  bv_decide

def Response (gs : List Gate) (B H : Word) (h m l : Mask) (t : Word) : Prop :=
  ∀ p, Missing gs B H p → ∀ f, (∀ k ∈ gs, parity f (eqn k) = mark p h (eqn k)) →
    parity f t = ((f h ^^ f m) ^^ decide (p=l))

private theorem path_xor {h a l v b c m : Mask}
    (p₁ : h = a ^^^ l) (p₂ : v = b ^^^ l) (p₃ : v = c ^^^ m) :
    h ^^^ m = a ^^^ b ^^^ c := by
  bv_decide

private theorem path_response {gs : List Gate} {tr : Bool} {H : Word} {h m l : Mask}
    (dis : ∀ x ∈ H, x ∉ core tr) (hh : h ∈ H) (mm : Missing gs (core tr) H m)
    (p : Via gs (core tr) H h m l) :
    ∃ t ∈ slots tr (h ^^^ m), Response gs (core tr) H h m l t := by
  obtain ⟨ml,v,hv,ne,a,ha,b,hb,c,hc,x,y,z⟩ := p
  obtain ⟨t,ht,r⟩ := slot_of_three ha hb hc
  have eq : h ^^^ m = a ^^^ b ^^^ c := by
    obtain ⟨g,_,gx⟩ := x
    obtain ⟨j,_,jy⟩ := y
    obtain ⟨k,_,kz⟩ := z
    have p₁ := eqn_xor gx
    have p₂ := eqn_xor jy
    have p₃ := eqn_xor kz
    exact path_xor p₁ p₂ p₃
  refine ⟨t,eq.symm ▸ ht,?_⟩
  intro p mp f hf
  have u := evaluate_mark dis hh hh ha mp ml x hf
  have w := evaluate_mark dis hh hv hb mp ml y hf
  have s := evaluate_mark dis hh hv hc mp mm z hf
  simp [Ne.symm ne] at u w s
  rw [r]
  simp only [parity,List.foldr_cons,List.foldr_nil,Bool.xor_false]
  exact bool_step _ _ _ _ _ _ _ _ u w s

private theorem pack_paths {gs : List Gate} {tr : Bool} {H L : Word} {h m : Mask}
    (hw : wellFormed gs = true) (fr : Fresh gs)
    (dis : ∀ x ∈ H, x ∉ core tr) (hh : h ∈ H) (mm : Missing gs (core tr) H m)
    (nd : L.Nodup) (paths : ∀ l ∈ L, Via gs (core tr) H h m l) :
    ∃ ts : List Word, ts.Nodup ∧ ts.length = L.length ∧
      ∀ t ∈ ts, t ∈ slots tr (h ^^^ m) ∧ ∃ l ∈ L, Response gs (core tr) H h m l t := by
  induction L with
  | nil => exact ⟨[],by simp⟩
  | cons l ls ih =>
    obtain ⟨nl,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨ts,nt,lt,rest⟩ := ih nd (fun x a => paths x (List.mem_cons_of_mem l a))
    have via := paths l List.mem_cons_self
    obtain ⟨t,ht,v⟩ := path_response dis hh mm via
    refine ⟨t::ts,List.nodup_cons.mpr ⟨?_,nt⟩,by simp [lt],?_⟩
    · intro hmem
      obtain ⟨_,x,hx,w⟩ := rest _ hmem
      have ne : l ≠ x := fun e => nl (e ▸ hx)
      obtain ⟨f,hf⟩ := perturb hw fr (mark l h)
      have eq := (v l via.1 f hf).symm.trans (w l via.1 f hf)
      simp [ne] at eq
    · intro s hs
      rcases List.mem_cons.mp hs with rfl | ht'
      · exact ⟨ht,l,List.mem_cons_self,v⟩
      · obtain ⟨a,x,hx,b⟩ := rest _ ht'
        exact ⟨a,x,List.mem_cons_of_mem l hx,b⟩

theorem outside_three {gs : List Gate} {tr : Bool} {H L : Word} {h m : Mask}
    (hw : wellFormed gs = true) (fr : Fresh gs)
    (dis : ∀ x ∈ H, x ∉ core tr) (hh : h ∈ H) (mm : Missing gs (core tr) H m)
    (nd : L.Nodup) (paths : ∀ l ∈ L, Via gs (core tr) H h m l) :
    L.length ≤ 3 := by
  obtain ⟨ts,n,len,ok⟩ := pack_paths hw fr dis hh mm nd paths
  rw [← len]
  suffices ts.length ≤ (slots tr (h ^^^ m)).length from Nat.le_trans this (slots_le _ _)
  have sub : ∀ t ∈ ts, t ∈ slots tr (h ^^^ m) := fun t ht => (ok t ht).1
  generalize slots tr (h ^^^ m) = us at sub ⊢
  clear ok len
  induction ts generalizing us with
  | nil => simp
  | cons t ts ih =>
    obtain ⟨nx,nd'⟩ := List.nodup_cons.mp n
    have hx := sub _ List.mem_cons_self
    have he := ih (us := us.erase t) nd' (by
      intro y hy
      have ne : y ≠ t := fun e => nx (e ▸ hy)
      exact (List.mem_erase_of_ne ne).mpr (sub _ (List.mem_cons_of_mem t hy)))
    rw [List.length_erase_of_mem hx] at he
    have pos := List.length_pos_of_mem hx
    rw [List.length_cons]
    omega

#print axioms MC.Sharing.outside_three
end MC.Sharing
