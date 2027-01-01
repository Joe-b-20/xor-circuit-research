import Origins
namespace MC.Reverse
open MC.Short MC.Sharing
set_option maxHeartbeats 3500000
variable {A B C : Board} {gs ds : List Gate} {us vs : Word}

theorem traceOne (a b r : Mask) (Q : Board) :
    Record [(a,b)] (vector ((a ^^^ b,r)::Q) ⊕ₘ vector ((a,r)::(b,r)::Q)) [r] := by
  have e : vector ((a ^^^ b,r)::Q) ⊕ₘ vector ((a,r)::(b,r)::Q) = bump (a,b) r ⊕ₘ blank := by
    funext x
    simp only [vecCons,bump,val,blank,addV]
    generalize unitV (a ^^^ b) r x = i
    generalize unitV a r x = j
    generalize unitV b r x = k
    generalize vector Q x = l
    bv_decide
  rw [e];exact .step _ _ .nil

theorem traceNone (v a b : Mask) (Q : Board) :
    vector ((v,a ^^^ b)::Q) = vector ((v,a)::(v,b)::Q) := by
  funext x
  by_cases e : v = x <;> simp [vecCons,addV,unitV,e,BitVec.xor_assoc]

theorem oddBalance (a b : Mask) :
    (bit (a ^^^ b) : Int) + 2*oo (a,b) = (bit a : Int) + bit b := by
  unfold oo bit
  rw [odd_additive _ _]
  cases oddMask a <;> cases oddMask b <;> decide

theorem traceSplit (a b r : Mask) (Q : Board) :
    Flow ((a ^^^ b,r)::Q) ((a,r)::(b,r)::Q) [(a,b)] [] [r] [] := by
  constructor
  · exact traceOne _ _ _ _
  · change Record [] (vector ((r,a ^^^ b)::flip Q) ⊕ₘ vector ((r,a)::(r,b)::flip Q)) []
    rw [traceNone,selfV];exact .nil
  · intro x; simp only [prim,uses,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_cons,List.count_nil,val];omega
  · intro x; simp only [side,uses,List.map_cons,List.map_nil,List.flatMap_nil,List.count_cons,List.count_nil];omega
  · change massO ((a ^^^ b)::prim Q) + 2*X [(a,b)] = massO (a::b::prim Q) + massO []
    have := oddBalance a b
    simp only [mass_cons,X,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,show massO [] = 0 from rfl]
    omega
  · change massO (r::r::side Q) + 2*X [] = massO (r::side Q) + massO [r]
    simp only [mass_cons,show massO [] = 0 from rfl,show X [] = 0 from rfl];omega

theorem traceMerge (v a b : Mask) (Q : Board) :
    Flow ((v,a)::(v,b)::Q) ((v,a ^^^ b)::Q) [] [(a,b)] [] [v] := by
  have p := traceSplit a b v (flip Q)
  have inv : flip (flip Q) = Q := by simp [flip,List.map_map,Function.comp_def]
  constructor
  · rw [← traceNone,selfV];exact .nil
  · rw [symV];exact p.front
  · intro x; simp only [prim,uses,List.map_cons,List.map_nil,List.flatMap_nil,List.count_cons,List.count_nil];omega
  · intro x; simp only [side,uses,List.map_cons,List.map_nil,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,List.count_cons,List.count_nil,val];omega
  · change massO (v::v::prim Q) + 2*X [] = massO (v::prim Q) + massO [v]
    simp only [mass_cons,show massO [] = 0 from rfl,show X [] = 0 from rfl];omega
  · change massO ((a ^^^ b)::side Q) + 2*X [(a,b)] = massO (a::b::side Q) + massO []
    have := oddBalance a b
    simp only [mass_cons,X,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,show massO [] = 0 from rfl]
    omega

theorem vecCarry (v : Mask × Mask) (A B : Board) :
    vector (v::A) ⊕ₘ vector (v::B) = vector A ⊕ₘ vector B := by
  cases v; funext x
  simp only [vecCons,addV]
  generalize unitV _ _ x = p
  generalize vector A x = q;generalize vector B x = r
  bv_decide

theorem Flow.carry (w : Mask × Mask) (p : Flow A B gs ds us vs) :
    Flow (w::A) (w::B) gs ds us vs := by
  constructor
  · rw [vecCarry];exact p.front
  · rw [show flip (w::A) = w.swap::flip A from rfl, show flip (w::B) = w.swap::flip B from rfl,vecCarry]
    exact p.back
  · intro x;have := p.countL x
    simp only [prim,List.map_cons,List.count_cons] at *;omega
  · intro x;have := p.countR x
    simp only [side,List.map_cons,List.count_cons] at *;omega
  · have := p.oddL;simp only [prim,List.map_cons,mass_cons] at *;omega
  · have := p.oddR;simp only [side,List.map_cons,mass_cons] at *;omega
end MC.Reverse
