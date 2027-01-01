import MixedBasics

namespace MC.Side.Optimal
set_option maxHeartbeats 0
set_option maxRecDepth 8192

def availAt (h : List Val) (z : Val) :=
  closure ((base ++ targets ++ h).filter fun v => v != z)

def closedAt (h : List Val) (z : Val) :=
  let C := availAt h z
  base.all (fun x => C.contains x) &&
  (targets ++ h).all fun t =>
    t == z || C.contains t || !(C.any fun x => C.contains (t ^^^ x))

def legal (h : List Val) (z : Val) :=
  let C := availAt h z
  C.any fun x => low x != 0 && low (z ^^^ x) != 0 && C.contains (z ^^^ x)

def candidates (h : List Val) :=
  (targets ++ h).filter (legal h)



def checkFresh (h : List Val) :=
  let C := candidates h
  (targets ++ h).all (closedAt h) && C.all fun a =>
    ![1,2,4,8].contains (low a) && C.all (fun b => low a != low b || a == b)
def validFresh (rows : List (List Val)) := rows.all checkFresh
end MC.Side.Optimal
