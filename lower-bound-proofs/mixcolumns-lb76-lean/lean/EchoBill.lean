import EchoPlan
namespace MC.Cut.Strip.Echo
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail
set_option maxHeartbeats 5500000
set_option maxRecDepth 14000
noncomputable section
open Classical
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y : Mask}
variable {I J : Word} {P : Bundle.Plan} {f b : Mask → Bool}

def jobsIn (P : Bundle.Plan) (j : Nat) (L : List Nat) :=
  L.flatMap fun i => if region j i then P.run i else []
def goalsIn (j : Nat) (L : List Nat) :=
  L.flatMap fun i => if region j i then primary (col i) else []
def jobs (P : Bundle.Plan) (j : Nat) := jobsIn P j positions
def goals (j : Nat) := goalsIn j positions

theorem runCost (G : List Gate) (I : Word) (T : Mask) (b f : Mask → Bool) :
    (rewriteRun I T b f G).length + (G.filter (saved b f)).length ≤
    G.length + (G.filter (extra I b f)).length := by
  induction G with
  | nil => simp [rewriteRun]
  | cons g G ih =>
    rw [show rewriteRun I T b f (g::G) = edit I T b f g ++ rewriteRun I T b f G from List.flatMap_cons]
    rw [List.length_append,List.length_cons,List.filter_cons,List.filter_cons]
    have c : I.contains (val g) = decide (val g ∈ I) := by simp
    by_cases m : val g ∈ I <;> cases y : b (val g) <;> cases k : f (val g) <;>
      cases l : clash f g <;>
      simp only [edit,saved,extra,c,decide_true,decide_false,Bool.not_true,Bool.not_false,m,y,k,l,
        Bool.and_true,Bool.and_false,
        Bool.false_eq_true,↓reduceIte,List.length_cons,List.length_nil] <;> omega

theorem sumCost (P : Bundle.Plan) (j : Nat) (T : Mask) (b f : Mask → Bool) (L : List Nat) :
    (L.map (Bundle.size (solution P j T b f))).sum + ((jobsIn P j L).filter (saved b f)).length ≤
    (L.map (Bundle.size P)).sum + ((jobsIn P j L).filter (extra (Bundle.supply P j) b f)).length +
    ((goalsIn j L).filter f).length := by
  induction L with
  | nil => simp [jobsIn,goalsIn]
  | cons i L ih =>
    by_cases m : region j i
    · have := runCost (P.run i) (Bundle.supply P j) T b f
      simp only [List.map_cons,List.sum_cons,jobsIn,goalsIn,List.flatMap_cons,if_pos m,
        List.filter_append,List.length_append] at ih ⊢
      rw [Bundle.size,show (solution P j T b f).run i = corrections T f (primary (col i)) ++
         rewriteRun (Bundle.supply P j) T b f (P.run i) from if_pos m,
         List.length_append,corrections,List.length_map,Bundle.size]
      omega
    simp only [List.map_cons,List.sum_cons,jobsIn,goalsIn,List.flatMap_cons,if_neg m,
      List.nil_append] at ih ⊢
    rw [Bundle.size,show (solution P j T b f).run i = P.run i from if_neg m,Bundle.size]
    omega

/-- Every choice of internal and external repairs is charged simultaneously. -/
theorem price (a : Setup P j T b f) :
    88 + ((jobs P j).filter (saved b f)).length ≤
    Bundle.totalCost P + ((jobs P j).filter (extra (Bundle.supply P j) b f)).length +
      ((goals j).filter f).length := by
  have w := Bundle.cost88 a.valid
  have z := sumCost P j T b f positions
  unfold Bundle.totalCost at w ⊢
  rw [show (solution P j T b f).root = P.root from rfl] at w
  unfold jobs goals
  omega

end
end MC.Cut.Strip.Echo
