import LightLimit
namespace MC.Cut.Strip.Fold.Triad.Three95
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor Replay Classical Bridge PortalFour
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
noncomputable section
variable {F : List Gate} {g h : Gate} {i j t r s u v w b k : Nat} {X Y Z W x y z : Mask}
variable {P Q : Bundle.Plan} {ρ σ : Mask → Mask}
variable {a d o e : Spot}
/-- The seven import sites cannot have seven distinct physical gates.
When the two straight masks share a stripe there are at most five. -/
def Collision (F : List Gate) (r s k t u : Nat) :=
  let gates := ((arrivals F r ++ arrivals F s) ++ arrivals F k).map Prod.snd
  gates.length = 7 ∧ ¬gates.Nodup ∧ ∃ M : List Gate, gates ⊆ M ∧ M ⊆ F ∧
    M.length ≤ (if t = u then 5 else 6)

theorem Frame.collision (q : Frame F r s k t u X Y) (tn : t ≠ 7) (un : u ≠ 7) (vn : v ≠ 7)
    (a : Pair F k v v Z W) (sum : Foreign F (Z ^^^ W))
    (ind : Four X Y Z W) (tr : Bridge.Triangle F k) :
    t ≠ v ∧ u ≠ v ∧ Collision F r s k t u := by
  obtain ⟨tv,uv,ρ,lin,x,y,z,w,c⟩ := q.triangleLimit tn un vn a sum ind tr
  let L := ((arrivals F r ++ arrivals F s) ++ arrivals F k).map Prod.snd
  have len : L.length = 7 := by
    obtain ⟨a,d,o,h,_⟩ := tr.2.2.2
    simp [L,q.bx.count,q.byy.count,h]
  have sub : L ⊆ F.filter (freeMap F ρ) := by
    intro g m
    obtain ⟨d,h,rfl⟩ := List.mem_map.mp m
    rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · exact ReaderCount.member (ReaderCount.reader q.ok q.bx h) x
      exact ReaderCount.member (ReaderCount.reader q.ok q.byy h) y
    exact ReaderCount.member (readerAt q.ok h (tr.1 _ h)) (gone lin z w (a.imports _ h))
  have repeatGate : ¬L.Nodup := by
    intro nd;have := subLen nd sub;split at c <;> omega
  exact ⟨tv,uv,len,repeatGate,_,sub,fun _ h => (List.mem_filter.mp h).1,c⟩

def Ordinary (F : List Gate) (r s k t u : Nat) (X Y : Mask) :=
  Frame F r s k t u X Y ∧ t ≠ 7 ∧ u ≠ 7 ∧
  ∃ v w Z W, Pair F k v w Z W ∧ v ≠ 7 ∧ w ≠ 7 ∧ Four X Y Z W ∧
    ((Bridge.DoubleEntry F k ∧ v ≠ w ∧ (∀ a ∈ arrivals F k, signal F a = Z ^^^ W) ∧
       (∀ z, Foreign F z → z = X ∨ z = Y ∨ z = Z ∨ z = W) ∧ Busy F k v w X Y) ∨
     (Bridge.Triangle F k ∧ v = w ∧ Foreign F (Z ^^^ W) ∧
       (∀ z, Foreign F z → z = X ∨ z = Y ∨ z = Z ∨ z = W ∨ z = Z ^^^ W) ∧
       t ≠ v ∧ u ≠ v ∧ Collision F r s k t u))

theorem sharpen (p : Valid F) (l : F.length ≤ 76) (z : At95 F) :
    UsesSeven F ∨ ∃ r s k t u X Y, Ordinary F r s k t u X Y := by
  rcases ordinary95 p l z with e|⟨r,s,k,t,u,X,Y,q,tn,un,v,w,Z,W,pair,vn,wn,ind,b⟩
  · exact .inl e
  refine .inr ⟨r,s,k,t,u,X,Y,q,tn,un,v,w,Z,W,pair,vn,wn,ind,?_⟩
  rcases b with h|⟨tr,d,f,cov⟩
  · exact .inl h
  subst w
  exact .inr ⟨tr,rfl,f,cov,q.collision tn un vn pair f ind tr⟩

/-- At physical size 76 and routed cost 95, the only surviving
all-ordinary shapes require four linearly independent foreign operands. -/
theorem boundary (p : Valid F) (l : F.length ≤ 76) (c : routedCost F = 95) :
    UsesSeven F ∨ ∃ r s k t u X Y, Ordinary F r s k t u X Y :=
  sharpen p l (at95 p l c)
end
end MC.Cut.Strip.Fold.Triad.Three95
