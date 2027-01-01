import MixedBasics
import MixedScan
import MixedOptimal

namespace MC.Side.Optimal
variable {H : List Val}

theorem optimal (n : H.length ≤ 5) (w : ∀ t ∈ targets, Reach H t) : Opt H :=
  optimalOfScan classified n w

end MC.Side.Optimal
