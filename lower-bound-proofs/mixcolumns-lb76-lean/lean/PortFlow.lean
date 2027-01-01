import UnionTotal
namespace MC.Ports
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint
set_option maxHeartbeats 2100000
set_option maxRecDepth 6400
variable {F T : List Gate} {t : Bool} {U : Word} {tag : Gate → Mask} {x y : Mask}

def made (F : List Gate) (tag : Gate → Mask) : Board := F.map fun g => (val g, tag g)
def spent (F : List Gate) (tag : Gate → Mask) : Board :=
  F.flatMap fun g => [(g.1,tag g),(g.2,tag g)]
def supply (t : Bool) (F : List Gate) (tag : Gate → Mask) := made F tag ++ stop t
def demand (t : Bool) (F : List Gate) (tag : Gate → Mask) := spent F tag ++ start t

theorem vecJoin (A B : Board) : vector (A ++ B) = vector A ⊕ₘ vector B := by
  induction A with
  | nil => funext z;simp [vector,addV,Reverse.blank]
  | cons p A ih =>
    cases p;rw [List.cons_append,vecCons,vecCons,ih,assocV]

theorem decompose {d : Vector} (p : Record F d U) (eq : U = F.map tag) :
    d = vector (made F tag) ⊕ₘ vector (spent F tag) := by
  induction p with
  | nil => funext z;simp [made,spent,vector,Reverse.blank,addV]
  | @step G a L g r v ih =>
    obtain ⟨e,m⟩ := List.cons.inj eq
    rw [e,ih m]
    change _ = vector ((val g,tag g)::made G tag) ⊕ₘ
      vector ((g.1,tag g)::(g.2,tag g)::spent G tag)
    rw [vecCons,vecCons,vecCons]
    funext z
    simp only [addV,bump]
    bv_decide

theorem balanced (p : Duality t F T U) (eq : U = F.map tag) :
    vector (supply t F tag) = vector (demand t F tag) := by
  have q := decompose p.recd eq
  rw [originKey] at q
  rw [supply,demand,vecJoin,vecJoin]
  funext x
  have j := congrFun q x
  simp only [addV] at j ⊢
  bv_decide

theorem inputsOf (t : Bool) (F : List Gate) (tag : Gate → Mask) :
    primary (supply t F tag) = wires F := by
  change primary (made F tag ++ stop t) = _
  rw [primary,List.map_append]
  have b := (endpoints t).2.2.1
  rw [primary] at b
  rw [b];simp [made,wires,Function.comp_def]

theorem tagsOf (t : Bool) (F : List Gate) (tag : Gate → Mask) :
    Reverse.side (supply t F tag) = F.map tag ++ rows (!t) := by
  rw [supply,Reverse.side,List.map_append]
  have b := (endpoints t).2.2.2.1
  rw [Reverse.side] at b
  rw [b];simp [made,Function.comp_def]

theorem readPort {A : Board} (n : (primary A).Nodup) (i : (x,y) ∈ A) :
    vector A x = y := by
  induction A with
  | nil => contradiction
  | cons p A ih =>
    obtain ⟨a,b⟩ := p
    obtain ⟨u,v⟩ := List.nodup_cons.mp n
    rw [vecCons]
    rcases List.mem_cons.mp i with h|h
    · cases h;simp [addV,unitV,offBoard A u]
    have ne : a ≠ x := by
      rintro rfl
      exact u (List.mem_map.mpr ⟨_,h,rfl⟩)
    simp [addV,unitV,ne,ih v h]

theorem pairedPort {A : Board} (n : (primary A).Nodup) :
    (primary A).map (vector A) = Reverse.side A := by
  rw [primary,List.map_map]
  apply List.map_congr_left
  intro a m
  exact readPort n m

theorem gatePort (t : Bool) (fr : Fresh F) (tag : Gate → Mask) {g : Gate} (m : g ∈ F) :
    vector (supply t F tag) (val g) = tag g :=
  readPort (by rw [inputsOf];exact wiresND fr) (List.mem_append.mpr
    (.inl (List.mem_map.mpr ⟨g,m,rfl⟩)))

theorem inside (p : Duality t F T U) (tag : Gate → Mask) :
    primary (demand t F tag) ⊆ wires F := by
  intro z m
  obtain ⟨⟨x,y⟩,r,rfl⟩ := List.mem_map.mp m
  rcases List.mem_append.mp r with i|i
  · obtain ⟨g,k,q⟩ := List.mem_flatMap.mp i
    apply allWires p.ok.1 k
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at q
    rcases q with ⟨rfl,_⟩|⟨rfl,_⟩ <;> simp [eqn]
  apply p.ok.2
  apply List.mem_append.mpr
  apply Or.inr
  change x ∈ rows t
  rw [← (endpoints t).1];exact List.mem_map.mpr ⟨_,i,rfl⟩
#print axioms MC.Ports.balanced
end MC.Ports
