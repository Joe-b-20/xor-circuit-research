import RankBoundary
import SpanResult
namespace MC.Cut.Strip.Fold
open MC.Short MC.Sharing MC.Reverse MC.Dual MC.Footprint MC.Ports
open Joint Routes Lens Flow Trail Portals Harbor
set_option maxHeartbeats 6500000
set_option maxRecDepth 16000
noncomputable section
variable {F G H : List Gate} {g h k : Gate} {i j t r : Nat} {T x y z : Mask}
variable {I J : Word} {P Q : Bundle.Plan} {ρ τ : Mask → Mask} {B : Nat → Nat}
open Replay
open Classical Bridge
namespace Triad
variable {w s : Nat} {X Y Z : Mask} {a d : Spot} {f u v : Nib} {N : Nat}

def tally (ρ : Mask → Mask) (I : Word) := (I.filter fun x => decide (ρ x ≠ x)).length
def bill (ρ : Mask → Mask) := (positions.map fun i => tally ρ (primary (col i))).sum
def Paid (P : Bundle.Plan) (ρ : Mask → Mask) :=
  ∀ i ∈ positions, ∀ x ∈ primary (col i), ρ x ∈ Bundle.stock P i
def Delta (P : Bundle.Plan) (ρ : Mask → Mask) := ∀ x, ρ x ^^^ x ∈ top P

theorem grow {R : Bundle.Plan} (a : Extends P Q) (b : Extends Q R) : Extends P R :=
  ⟨List.Subset.trans a.base b.base,fun i => List.Subset.trans (a.store i) (b.store i)⟩

theorem rowFix {σ : Mask → Mask} (b : Build [] P) (s : i ∈ positions)
    (m : ∀ x ∈ I, ρ x ∈ Bundle.stock P i) (d : Delta P σ)
    (k : ∀ x, ρ x ^^^ τ x = σ x ^^^ x) :
    ∃ Q, Build [] Q ∧ Extends P Q ∧ (∀ x ∈ I, τ x ∈ Bundle.stock Q i) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + tally σ I := by
  induction I with
  | nil => exact ⟨P,b,stays _,by simp,by simp [tally]⟩
  | cons x I ih =>
    obtain ⟨Q,c,l,u,v⟩ := ih (fun y h => m _ (List.mem_cons_of_mem _ h))
    have a := l.store i (m _ List.mem_cons_self)
    have h := k x
    by_cases eq : σ x = x
    · have e : ρ x = τ x := by bv_decide
      rw [e] at a
      exact ⟨Q,c,l,by simpa using And.intro a u,by simpa [tally,eq] using v⟩
    have z := here Q i (l.base (d x))
    obtain ⟨R,r,w,f,cost⟩ := c.extendAt s a z
    have e : ρ x ^^^ (σ x ^^^ x) = τ x := by bv_decide
    rw [e] at f
    refine ⟨R,r,grow l w,?_,?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl|hy
      · exact f
      exact w.store i (u _ hy)
    · simp [tally,eq] at v ⊢;omega

theorem restore {σ : Mask → Mask} (b : Build [] P) (m : Paid P ρ) (d : Delta P σ)
    (k : ∀ x, ρ x ^^^ τ x = σ x ^^^ x) :
    ∃ Q, Build [] Q ∧ top P ⊆ top Q ∧ Paid Q τ ∧ Bundle.totalCost Q ≤ Bundle.totalCost P + bill σ := by
  suffices ∀ L : List Nat, L ⊆ positions → ∃ Q, Build [] Q ∧ Extends P Q ∧
      (∀ i ∈ L, ∀ x ∈ primary (col i), τ x ∈ Bundle.stock Q i) ∧
      Bundle.totalCost Q ≤ Bundle.totalCost P + (L.map fun i => tally σ (primary (col i))).sum by
    obtain ⟨Q,c,l,u,z⟩ := this _ (List.Subset.refl _)
    exact ⟨Q,c,l.base,u,z⟩
  intro L sub
  induction L with
  | nil => exact ⟨P,b,stays _,by simp,by simp⟩
  | cons i L ih =>
    obtain ⟨Q,c,l,u,v⟩ := ih (fun _ h => sub (List.mem_cons_of_mem _ h))
    have s := sub List.mem_cons_self
    obtain ⟨R,r,w,f,cost⟩ := rowFix c s (ρ:=ρ) (fun x h => l.store i (m _ s _ h))
      (σ:=σ) (fun x => l.base (d x)) k
    refine ⟨R,r,grow l w,?_,?_⟩
    · intro j hj x hx
      rcases List.mem_cons.mp hj with rfl|hj
      · exact f _ hx
      exact w.store j (u _ hj _ hx)
    · simp only [List.map_cons,List.sum_cons];omega

def Repair (P : Bundle.Plan) (ρ : Mask → Mask) (n : Nat) :=
  ∀ Q, Build [] Q → top P ⊆ top Q → Paid Q ρ →
    ∃ R, Bundle.Valid R ∧ Bundle.totalCost R ≤ Bundle.totalCost Q + n

theorem single (d : Delta P ρ) : Repair P ρ (bill ρ) := by
  intro Q b l m
  obtain ⟨R,c,_,out,cost⟩ := restore b m (σ:=ρ) (fun x => l (d x)) (τ:=id) (fun _ => rfl)
  exact ⟨R,⟨c.wf,c.fr,c.ready,fun i s _ hx => out _ s _ hx⟩,cost⟩

def plus (ρ τ : Mask → Mask) (x : Mask) := ρ x ^^^ τ x ^^^ x
theorem two (a : Delta P ρ) (d : Delta P τ) : Repair P (plus ρ τ) (bill ρ + bill τ) := by
  intro Q b l m
  obtain ⟨R,c,v,out,cost⟩ := restore b m (σ:=ρ) (fun x => l (a x)) (τ:=τ)
    (fun x => by unfold plus;bv_decide)
  obtain ⟨S,t,k⟩ := single d R c (List.Subset.trans l v) out
  exact ⟨S,t,by omega⟩

end Triad
end
end MC.Cut.Strip.Fold
