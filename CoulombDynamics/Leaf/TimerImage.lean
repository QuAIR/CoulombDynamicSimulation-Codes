module

public import CoulombDynamics.Leaf.MachineImage
public import CoulombDynamics.Leaf.TimerInput

/-!
# A numerical preparation table for the walk compiler

The first machine computes the timer entries. One second table
supplies the fixed fields for the input of the path evaluator.
The replay has no argument referring to the family of valid states.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Timer

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Execution CoulombDynamics.Workspace
open CoulombDynamics.Leaf.Formula CoulombDynamics.Leaf.Expr

structure Preparation (D : Type) [Fintype D] (q a t : ℕ) where
  clock : Expr.Image (Pins D q) q (updateCost q a)
  initial : Sheet (Fintype.card (Pins D q)) (Fintype.card (Pins D q ⊕ Register q)) (t+1)

namespace Preparation

variable {X : Type*} {D : Type} {q J a t k w : ℕ} {x : X → Bits D}
  {P : X → Pattern (Position q) J q} {r : X → Register q → ℤ}
  (h : ∀ i : Fin q, Walk.Readable (state x P i.val) a P)
  (hr : ∀ i, Integer (state x P q) t (fun s => r s i))

def form : Pins D q ⊕ Register q → Expr (Pins D q)
  | .inl i => .var i
  | .inr i => (hr i).val

theorem form_weight (i : Pins D q ⊕ Register q) : (form hr i).weight ≤ t+1 := by
  cases i with
  | inl i => exact Nat.succ_le_succ (Nat.zero_le _)
  | inr i => exact (hr i).property.1.trans (Nat.le_succ _)

variable [Fintype D] [Address D] [DecidableEq D]

def capture : Preparation D q a t where
  clock := Expr.Image.pack (build h).val (build h).property.1
  initial := Sheet.pack (form hr) (form_weight hr)

def replay (p : Preparation D q a t) (w : ℕ) :
    Pins D q ⊕ Register q → Network D (Arithmetic.Z w) :=
  let init := Expr.Image.replay (seed w) p.clock
  let data := Sheet.replay (selectField (I:=Pins D q) w) (Pins D q ⊕ Register q) p.initial
  fun i => init.thenNet (data i)

theorem replay_capture (hq : q ≤ 2^k) (hw : (k+1)*updateCost q a < w)
    (hw' : (k+1)*(t+1) < w) :
    replay (capture h hr) w = (input h hq hw hr hw').val := by
  simp only [replay,capture]
  rw [Expr.Image.replay_pack,Sheet.replay_pack]
  funext i
  cases i <;> rfl

theorem size (hq : q ≤ 2^k) (hw : (k+1)*updateCost q a < w)
    (hw' : (k+1)*(t+1) < w) (i : Pins D q ⊕ Register q) :
    (replay (capture h hr) w i).size ≤ inputCost (Fintype.card D) q w a (t+1) := by
  rw [replay_capture h hr hq hw hw']
  exact (input h hq hw hr hw').property.1 i

end Preparation
end CoulombDynamics.Leaf.Timer
