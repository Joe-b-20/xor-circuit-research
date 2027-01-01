import JointRows
namespace MC.Cut.Strip.RankEdit
open Kind
set_option maxRecDepth 6000
set_option maxHeartbeats 8000000
def charge (d : Kind) (u : Nib) (l r : Dict) := L d (flag u ||| l) + R d r

def priceTrial (k : Kind) (u v : Nib) (n : Nat) :=
  certified (charge k u) n (add u v (target k))

def ev (u : Nib) := ([3,5,6,9,10,12,15] : List Nib).contains u
end MC.Cut.Strip.RankEdit
