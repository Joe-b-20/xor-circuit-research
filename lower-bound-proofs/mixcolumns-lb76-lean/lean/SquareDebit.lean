import SquareReader
namespace MC.Cut.Strip.Fold.Triad.Straight
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
open Three95

def Square (X Y Z W x : Mask) := x = X ^^^ Z ∨ x = X ^^^ W ∨ x = Y ^^^ Z ∨ x = Y ^^^ W

theorem squareXor {a b c d : Mask} (ha : Square X Y Z W a) (hb : Square X Y Z W b)
    (hc : Square X Y Z W c) (hd : Square X Y Z W d)
    (ab : a ≠ b) (ac : a ≠ c) (ad : a ≠ d) (bc : b ≠ c) (bd : b ≠ d) (cd : c ≠ d) :
    a ^^^ b = c ^^^ d := by
  unfold Square at *;bv_decide

theorem squareDebit {D E : List Gate} (p : Routes.Valid F) (nd : D.Nodup)
    (sub : D ⊆ F) (se : E ⊆ F)
    (inS : ∀ g ∈ D, Square X Y Z W (val g))
    (reach : ∀ g ∈ D, ∃ h ∈ E, Child g h) : D.length ≤ E.length + 1 := by
  have sel (g) : ∃ h, g ∈ D → h ∈ E ∧ Child g h := by
    by_cases m : g ∈ D
    · obtain ⟨h,t⟩ := reach _ m
      exact ⟨_,fun _ => t⟩
    exact ⟨g,fun k => (m k).elim⟩
  let f := fun g => Classical.choose (sel g)
  have nxt (g) (m : g ∈ D) : f g ∈ E ∧ Child g (f g) := Classical.choose_spec (sel g) m
  have img (A : List Gate) (s : A ⊆ D) : A.map f ⊆ E := by
    intro x u
    obtain ⟨g,m,rfl⟩ := List.mem_map.mp u
    exact (nxt _ (s m)).1
  have diff {g h} (m : g ∈ D) (n : h ∈ D) (e : g ≠ h) : val g ≠ val h :=
    fun t => e (sameGate p.fr (sub n) (sub m) t)
  have pair {g h} (m : g ∈ D) (n : h ∈ D) (e : g ≠ h) (u : f g = f h) :
      val (f g) = val g ^^^ val h := by
    have a := (nxt _ m).2
    have b : Child h (f g) := u.symm ▸ (nxt _ n).2
    have v := diff m n e
    unfold Child at a b
    change (f g).1 ^^^ (f g).2 = _
    bv_decide
  by_cases inj : ∀ g ∈ D, ∀ h ∈ D, f g = f h → g = h
  · have y := subLen (injMapND nd inj) (img _ (List.Subset.refl _))
    rw [List.length_map] at y
    omega
  obtain ⟨g,m,h,n,ne,y⟩ : ∃ g ∈ D, ∃ h ∈ D, g ≠ h ∧ f g = f h := by
    apply Classical.byContradiction;intro bad
    exact inj (fun _ m _ n eq => Classical.byContradiction (fun ne => bad ⟨_,m,_,n,ne,eq⟩))
  have rem : D.erase g ⊆ D := List.erase_subset
  have out : g ∉ D.erase g := nd.not_mem_erase
  have unique {a} (o : a ∈ D.erase g) (v : f g = f a) : a = h := by
    have ga : g ≠ a := fun t => out (t.symm ▸ o)
    have c := pair m n ne y
    have d := pair m (rem o) ga v
    exact sameGate p.fr (sub n) (sub (rem o)) (by bv_decide)
  have inj2 : ∀ a ∈ D.erase g, ∀ b ∈ D.erase g, f a = f b → a = b := by
    intro a l b r eq
    by_cases u : f g = f a
    · exact (unique l u).trans (unique r (u.trans eq)).symm
    have ga : g ≠ a := fun t => out (t.symm ▸ l)
    have gb : g ≠ b := fun t => out (t.symm ▸ r)
    have ha : h ≠ a := fun t => u (t ▸ y)
    have hb : h ≠ b := fun t => u ((show f g = f b from t ▸ y).trans eq.symm)
    apply Classical.byContradiction;intro ab
    have a1 := rem l;have b1 := rem r
    have e := squareXor (inS _ m) (inS _ n) (inS _ a1) (inS _ b1) (diff m n ne)
      (diff m a1 ga) (diff m b1 gb) (diff n a1 ha) (diff n b1 hb) (diff a1 b1 ab)
    exact u (sameGate p.fr (se (nxt _ a1).1) (se (nxt _ m).1)
      ((pair m n ne y).trans (e.trans (pair a1 b1 ab eq).symm)))
  have y := subLen (injMapND (nd.erase _) inj2) (img _ rem)
  rw [List.length_map,List.length_erase_of_mem m] at y
  omega

#print axioms squareDebit
end
end MC.Cut.Strip.Fold.Triad.Straight
