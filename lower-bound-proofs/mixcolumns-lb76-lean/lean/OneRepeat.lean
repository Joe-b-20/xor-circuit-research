import CrossingCertificate
namespace MC.Cut.Strip.Fold.Triad.Exterior
open MC.Short MC.Sharing MC.Reverse MC.Footprint MC.Ports
open Routes
open Seventh (incoming)
open Triple (quiet)
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
variable {F I : List Gate} {g : Gate} {x y : Mask} {k s : Nib}
variable {T : List (Nib × Mask)} {R : Word} {U : List Nib}
open Palette
variable {X V W : List Nib} {D L S : List (Nib × Mask)}

/-- Use the final entry for each key as its representative.
The other entries form a list of length exactly the excess. -/
theorem encodeExcess (R : Word) :
    ∃ (E : Word) (f : Mask → Mask), E.length = excess R ∧
      ∀ x ∈ R, x ∈ E ∨ x = f (key x) := by
  induction R with
  | nil => exact ⟨[],id,rfl,by simp⟩
  | cons a t ih =>
    obtain ⟨E,f,n,h⟩ := ih
    by_cases j : key a ∈ t.map key
    · refine ⟨a::E,f,by simp [excess,j,n,Nat.add_comm],?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | w
      · exact .inl List.mem_cons_self
      exact (h x w).imp_left (List.mem_cons_of_mem a)
    · refine ⟨E,fun k => if k = key a then a else f k,by simp [excess,j,n],?_⟩
      intro x m
      rcases List.mem_cons.mp m with rfl | w
      · right; simp
      have neq : key x ≠ key a := fun e => j (List.mem_map.mpr ⟨_,w,e⟩)
      simpa only [if_neg neq] using h x w

/-- All roots have one default reading per key, plus a global list of exceptions. -/
theorem encodeRoots (F : List Gate) :
    ∃ (E : Word) (f : Mask → Mask), E.length = effective F ∧
      ∀ x ∈ base F, x &&& TwoHoles.in12 = f (key x) ∨
        ∃ y ∈ E, key x = key y ∧ x &&& TwoHoles.in12 = y &&& TwoHoles.in12 := by
  obtain ⟨E,f,n,h⟩ := encodeExcess (collapse (base F))
  refine ⟨E,fun k => f k &&& TwoHoles.in12,n,?_⟩
  intro x m
  obtain ⟨y,v,e,j⟩ := coverage x m
  have w : x &&& TwoHoles.in12 = y &&& TwoHoles.in12 := by bv_decide
  rcases h y v with p|p
  · exact .inr ⟨y,p,e,w⟩
  left
  rw [e,w]
  exact congrArg (· &&& TwoHoles.in12) p

private theorem mask_xor (x y : Mask) :
    (x ^^^ y) &&& TwoHoles.in12 =
      (x &&& TwoHoles.in12) ^^^ (y &&& TwoHoles.in12) := by bv_decide

theorem oneRepeatProfile (n : effective F = 1) :
    ∃ K d : Mask, ∀ x ∈ base F, ∀ y ∈ base F, key x = key y →
      (x ^^^ y) &&& TwoHoles.in12 ≠ 0 →
      key x = K ∧ (x ^^^ y) &&& TwoHoles.in12 = d := by
  obtain ⟨E,f,h,c⟩ := encodeRoots F
  obtain ⟨u,rfl⟩ := List.length_eq_one_iff.mp (h.trans n)
  refine ⟨key u,f (key u) ^^^ (u &&& TwoHoles.in12),?_⟩
  intro x mx y my xy dx
  have a := c x mx
  have b := c y my
  simp only [List.mem_singleton,exists_eq_left] at a b
  rw [mask_xor] at dx ⊢
  rw [← xy] at b
  rcases a with p|⟨k,p⟩ <;> rcases b with q|⟨l,q⟩
  · simp [p,q] at dx
  · exact ⟨l,by rw [p,q,l]⟩
  · exact ⟨k,by rw [p,q,k,BitVec.xor_comm]⟩
  · simp [p,q] at dx

theorem oneRepeat {a b : Mask} (n : effective F = 1)
    (ma : a ∈ base F) (mb : b ∈ base F) (ab : key a = key b)
    (da : (a ^^^ b) &&& TwoHoles.in12 ≠ 0)
    (mx : x ∈ base F) (my : y ∈ base F) (xy : key x = key y)
    (dx : (x ^^^ y) &&& TwoHoles.in12 ≠ 0) :
    key x = key a ∧ (x ^^^ y) &&& TwoHoles.in12 = (a ^^^ b) &&& TwoHoles.in12 := by
  obtain ⟨K,d,h⟩ := oneRepeatProfile n
  obtain ⟨k,e⟩ := h x mx y my xy dx
  obtain ⟨j,s⟩ := h a ma b mb ab da
  exact ⟨k.trans j.symm,e.trans s.symm⟩

/-- The two additional readings may belong to the same key. -/
theorem twoRepeatValues (n : effective F = 2) :
    ∃ (K J a b : Mask) (f : Mask → Mask), ∀ x ∈ base F,
      x &&& TwoHoles.in12 = f (key x) ∨
        (key x = K ∧ x &&& TwoHoles.in12 = a) ∨
        (key x = J ∧ x &&& TwoHoles.in12 = b) := by
  obtain ⟨E,f,h,c⟩ := encodeRoots F
  have z := h.trans n
  rcases E with _ | ⟨u,t⟩
  · contradiction
  obtain ⟨v,rfl⟩ := List.length_eq_one_iff.mp (Nat.succ.inj z)
  refine ⟨key u,key v,u &&& TwoHoles.in12,v &&& TwoHoles.in12,f,?_⟩
  intro x m
  rcases c x m with p|⟨y,my,ky,q⟩
  · exact .inl p
  simp at my
  rcases my with rfl|rfl
  · exact .inr (.inl ⟨ky,q⟩)
  · exact .inr (.inr ⟨ky,q⟩)

/-- A nonzero difference comes from one exceptional reading, or from
the pair of exceptions if both are at the same key. -/
theorem twoRepeatProfile (n : effective F = 2) :
    ∃ K J d e : Mask, ∀ x ∈ base F, ∀ y ∈ base F, key x = key y →
      (x ^^^ y) &&& TwoHoles.in12 ≠ 0 →
      (key x = K ∧ (x ^^^ y) &&& TwoHoles.in12 = d) ∨
      (key x = J ∧ (x ^^^ y) &&& TwoHoles.in12 = e) ∨
      (key x = K ∧ K = J ∧ (x ^^^ y) &&& TwoHoles.in12 = d ^^^ e) := by
  obtain ⟨K,J,a,b,f,c⟩ := twoRepeatValues n
  refine ⟨K,J,f K ^^^ a,f J ^^^ b,?_⟩
  intro x mx y my xy dx
  have u := c x mx
  have v := c y my
  rw [mask_xor] at dx ⊢
  rw [← xy] at v
  rcases u with p|⟨k,p⟩|⟨k,p⟩ <;> rcases v with q|⟨l,q⟩|⟨l,q⟩
  · simp [p,q] at dx
  · exact .inl ⟨l,by rw [p,q,l]⟩
  · exact .inr (.inl ⟨l,by rw [p,q,l]⟩)
  · exact .inl ⟨k,by rw [p,q,k,BitVec.xor_comm]⟩
  · simp [p,q] at dx
  · have h := k.symm.trans l
    exact .inr (.inr ⟨k,h,by rw [p,q,h]; bv_decide⟩)
  · exact .inr (.inl ⟨k,by rw [p,q,k,BitVec.xor_comm]⟩)
  · have h := l.symm.trans k
    exact .inr (.inr ⟨l,h,by rw [p,q,h]; bv_decide⟩)
  · simp [p,q] at dx
end MC.Cut.Strip.Fold.Triad.Exterior
