import PieceSix
import PieceSlack
import Contact
namespace MC.Pieces
open MC.Sharing MC.Short MC.Reverse
set_option maxHeartbeats 3400000
set_option maxRecDepth 6000
variable {t : Bool} {L : Program} {W : Word} {B : Blocks}

theorem collisions {x : Word} (m : x ∈ sixList t) :
    position t x ∈ positions t ∧ ∀ y ∈ sixList t, position t x = position t y →
        ∃ a ∈ x, a ∈ y := by
  have a : conflictOK t = true := by
    cases t
    · exact catalog.2.2.1
    exact catalog.2.2.2
  unfold conflictOK at a
  obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp (List.all_eq_true.mp a x m)
  refine ⟨List.contains_iff_mem.mp h,?_⟩
  intro y i e
  have q := List.all_eq_true.mp k y i
  simpa [e] using q

theorem colors (v : Valid B) (s : words B ⊆ core t) :
    ∃ J : List Nat, J.Nodup ∧ J.length = (atoms B).length ∧
      ∀ j ∈ J, ∃ R ∈ sixList t, R ⊆ words B ∧ position t R = j := by
  induction B with
  | nil => exact ⟨[],by simp,rfl,by simp⟩
  | cons p B ih =>
    obtain ⟨a,i,w,j⟩ := cut v s
    obtain ⟨J,d,k,u⟩ := ih w j
    have y : ∀ z ∈ J, ∃ R ∈ sixList t, R ⊆ words (p::B) ∧ position t R = z := by
      intro z m
      obtain ⟨R,b,c,e⟩ := u z m
      exact ⟨R,b,fun _ l => by rw [wordsCons];exact List.mem_append_right _ (c l),e⟩
    cases e : atom p
    · exact ⟨J,d,by simpa [atoms,e] using k,y⟩
    obtain ⟨x,h,r⟩ := complete a.nd i a.zero (atomCounts e).2
    have diff : position t x ∉ J := by
      intro z
      obtain ⟨R,b,c,f⟩ := u _ z
      obtain ⟨l,g,m⟩ := (collisions h).2 _ b f.symm
      have lnd := v.2
      rw [wordsCons] at lnd
      exact (List.nodup_append.mp lnd).2.2 _ (r.mem_iff.mp g) _ (c m) rfl
    refine ⟨position t x :: J,List.nodup_cons.mpr ⟨diff,d⟩,by simpa [atoms,e] using k,?_⟩
    intro z m
    rcases List.mem_cons.mp m with rfl|q
    · exact ⟨x,h,fun _ l => by rw [wordsCons];exact List.mem_append_left _ (r.mem_iff.mp l),rfl⟩
    exact y z q

def available (t : Bool) (W : Word) :=
  (positions t).filter fun j => (sixList t).any fun R => position t R == j && R.all W.contains

theorem pack (v : Valid B) (s : words B ⊆ core t) (i : words B ⊆ W) :
    (atoms B).length ≤ (available t W).length := by
  obtain ⟨J,n,k,q⟩ := colors v s
  rw [← k]
  apply subLen n
  intro j m
  obtain ⟨R,b,c,rfl⟩ := q j m
  refine List.mem_filter.mpr ⟨(collisions b).1,List.any_eq_true.mpr ⟨R,b,?_⟩⟩
  exact Bool.and_eq_true_iff.mpr ⟨beq_self_eq_true _,List.all_eq_true.mpr
    fun _ l => List.contains_iff_mem.mpr (i (c l))⟩

theorem packingBound (n : W.Nodup) (s : W ⊆ core t) (d : Shows L W) :
    3*W.length ≤ 4*L.length + 2*(available t W).length ∧
    (available t W).length ≤ (if t then 7 else 5) ∧
    (2*W.length = 3*L.length → L.length ≤ 4*(available t W).length) := by
  obtain ⟨B,x⟩ := stability n s d
  have i : words B ⊆ W := fun _ l => x.split.onWords.mem_iff.mp l
  have a := pack x.split.valid (t := t) (fun _ l => s (i l)) i
  have y := x.force
  have j : (available t W).length ≤ (positions t).length := List.length_filter_le _ _
  rw [show (positions t).length = (if t then 7 else 5) by cases t <;> rfl] at j
  exact ⟨by omega,j,by omega⟩

#print axioms MC.Pieces.packingBound
end MC.Pieces
