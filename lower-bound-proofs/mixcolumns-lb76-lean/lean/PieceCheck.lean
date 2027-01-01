import PieceSearch
namespace MC.Pieces
set_option maxRecDepth 8500
theorem tallyF : stats false = (60,248,1476,false) := by native_decide
theorem tallyT : stats true = (84,276,1300,false) := by native_decide

theorem impossible (t : Bool) : possible 9 44 (pool t) = false := by
  cases t
  · exact congrArg (fun v => v.2.2.2) tallyF
  exact congrArg (fun v => v.2.2.2) tallyT

#print axioms MC.Pieces.impossible
end MC.Pieces
