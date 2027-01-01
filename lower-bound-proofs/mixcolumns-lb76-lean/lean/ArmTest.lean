import ArmSite
namespace MC.Demand
open MC.Short MC.Sharing MC.Reverse MC.Lane MC.Dual MC.Matching
set_option maxHeartbeats 1500000
set_option maxRecDepth 6500

def forwardRoster := fullRows (core false)
def reverseRoster := fullRows (core true)
def roster (t : Bool) := if t then reverseRoster else forwardRoster
def indexOf (t : Bool) (L : Bundle) := (cachedRows t).findIdx (fun y => L.any (·.contains y)) % 8
theorem roster_eq (t : Bool) : roster t = fullRows (core t) := by cases t <;> rfl
theorem index_eq (t : Bool) : indexOf t = place t := by unfold indexOf;rw [cache_eq];rfl

/-- A same-position or next-position pair must respond to every
full helper in the other orientation at the reference position. -/
def hears (t : Bool) (P : Duo) :=
  (roster (!t)).all fun r =>
    let i := indexOf (!t) r.2
    (loc t P != i && loc t P != nextSite t i) || claimed t P r.1

theorem sound (t : Bool) : (pool t).all (hears t) := by
  cases t <;> native_decide

def channel (t : Bool) (p : Mask × Mask) := if t then p.2 else p.1
def hit (P : Duo) (x : Mask) := P.1.2.flatten.contains x && P.2.2.flatten.contains x

/-- If an extra helper misses both opposite tags, then a matched signal
would have to occur twice on *both* sides. -/
def trap (t : Bool) (P Q : Duo) :=
  (roster t).all fun r =>
    indexOf t r.2 != nextSite t (loc t P) ||
    responds t r.2 Q.1.1 || responds t r.2 Q.2.1 ||
    boundaryPairs.any fun p =>
      let x := channel t p
      (P.1.2.flatten.contains x || P.2.2.flatten.contains x) &&
        r.2.flatten.contains x && hit Q (channel (!t) p)

def sealsAt (d : Duo × Duo) :=
  loc false d.1 != loc true d.2 || (trap false d.1 d.2 && trap true d.2 d.1)

theorem seals : graph.all sealsAt := by native_decide
#print axioms MC.Demand.sound
#print axioms MC.Demand.seals
end MC.Demand
