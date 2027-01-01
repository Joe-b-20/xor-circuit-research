import PortalsCore
namespace MC.Cut.Strip.Portals
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

variable {a b' d : Spot} {A : Mask}

def signal (F : List Gate) (a : Spot) := Flow.incoming F a.1 a.2

structure Picks (F : List Gate) (r : Nat) (f : TestBit) (i : Nat) (g : Gate) : Prop where
  valid : Valid F
  lin : Linear f
  mem : g ∈ F
  use : i ∈ usesAt F g
  loc : block i = r
  yes : f (Flow.incoming F i g)
  only : ∀ j h, h ∈ F → j ∈ usesAt F h → block j = r → f (Flow.incoming F j h) →
    (j,h) = (i,g)

theorem Picks.ord (c : Picks F r f i g) (s : j ∈ positions) (d : block j = r)
    (m : x ∈ wires F) (u : usedAt F j x) (v : label F f j x) : i ≤ j := by
  obtain ⟨k,h,a,b,z,l,t⟩ := findInput c.valid c.lin c.valid.ok.1 (List.Subset.refl _) s m u v
  rw [← show k = i from congrArg Prod.fst (c.only _ _ a b (z.trans d) t)]
  exact l

theorem Picks.start (c : Picks F r f i g) : label F f i (val g) := by
  obtain ⟨A,B,v⟩ := List.mem_iff_append.mp c.mem
  have w : wellFormed (g::B) := tailWF (A:=A) (by rw [←v];exact c.valid.ok.1)
  have y : B ⊆ F := by rw [v];exact fun _ m => List.mem_append_right _ (List.mem_cons_of_mem _ m)
  have n : g ∉ B := by
    have e := gatesND c.valid.fr
    rw [v,List.nodup_append] at e
    exact (List.nodup_cons.mp e.2.1).1
  have s := (List.mem_filter.mp c.use).1
  obtain ⟨u1,u2⟩ := c.valid.closed _ c.mem i s (used c.use)
  obtain ⟨⟨a,b⟩,wf⟩ := wf_cons.mp w
  have e (x) (m : x ∈ wires B) (u : usedAt F i x) : label F f i x = false := by
    apply Bool.eq_false_iff.mpr;intro h
    obtain ⟨k,t,l,o,d,_,z⟩ := findInput c.valid c.lin wf y s m u h
    have eq : t = g := congrArg Prod.snd (c.only _ _ (y l) o (d.trans c.loc) z)
    exact n (eq ▸ l)
  rw [rule c.lin c.use,e _ a u1,e _ b u2,c.yes];rfl

theorem Picks.safe (c : Picks F r f i g) (z : block j = r) (d : dropHigh j)
    (m : x ∈ box (stage F) j F) (u : usedAt F j x) (n : x ∉ stage F)
    (l : label F f j x) : seeAt i (val g) &&& stripe j = 0 := by
  have b : j = 1 ∨ j = 4 := by simpa [dropHigh] using d
  obtain ⟨h,y,e,_⟩ := ((boxInfo _ _ _).2.2 x m).resolve_left n
  have w : x ∈ wires F := e ▸ tailVal (List.mem_map_of_mem y)
  have s : j-1 = 0 ∨ j-1 = 3 := by omega
  have t : j-1 + 1 = j := by omega
  have a : usedAt F (j-1) x := borrowed s (by rw [t];exact m) (by rw [t];exact u)
  have y : label F f (j-1) x := by
    have h := movedLabel F f j x;rw [place,if_pos ⟨d,m⟩] at h
    exact h.trans l
  have o := c.ord (prevPlain d).2 ((blockEq d).trans z) w a y
  have k := c.loc
  have e : i = j-1 := by
    rw [block,if_pos d] at z
    unfold block at k;split at k <;> omega
  have p : Lens.window i &&& stripe j = 0 := by rw [e];rcases b with rfl|rfl <;> decide
  unfold seeAt;bv_decide

end
end MC.Cut.Strip.Portals
