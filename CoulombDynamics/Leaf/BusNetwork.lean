module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Formula
public import CoulombDynamics.Leaf.Registers
public import CoulombDynamics.Leaf.Bus

/-!
# Compiling a vector of Boolean formulas

Each output bit evaluates its signed expression at one extra bit of
precision and copies out the result of a positivity test. The input may
be restricted to the image of an arbitrary family of bit strings.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
namespace Formula.Bus
open CoulombDynamics.Leaf.Expr Network

variable {X : Type*} {I D : Type} [Fintype I] [DecidableEq I] [Fintype D] [Address D] [DecidableEq D]
  {u : X → Bits I} {v : X → Bits D} {a : ℕ}

def testCost (w a : ℕ) :=
  a * nodeCost w (w^2 + 24*w+3) + (169*w^2+1014*w+289) + (1+w)

def circuitCost (d a : ℕ) := d*(testCost (a+1) a+d+3)

def compile (h : Bus (fun x => bits (u x)) a v) :
    { p : Network I D // p.size ≤ circuitCost (Fintype.card D) a ∧ ∀ x, p.run (u x) = v x } := by
  let f i := (h i).val
  have hf i := (h i).property.1
  have he i := (h i).property.2
  let w := a+1
  let out (i : D) := ((f i).term.build (Expr.wire w)).thenNet (positive w)
  refine ⟨Expr.assemble out, Expr.assemble_size _ (t:=testCost w a) ?_, ?_⟩
  · intro i
    dsimp only [out]
    rw [size_thenNet,Fintype.card_sum,Fintype.card_unit,Fintype.card_fin]
    exact Nat.add_le_add_right (Nat.add_le_add
      ((build_size (Expr.wire w) (wire_size w) _).trans (Nat.mul_le_mul_right _ (hf i)))
      (positive_size w)) _
  · intro x
    funext i
    have hg : (0+1)*(f i).term.weight < w := by simpa [w] using Nat.lt_succ_of_le (hf i)
    rw [Expr.assemble_run]
    dsimp only [out]
    rw [run_thenNet,positive_run,
      build_eval (Expr.wire w) _ _ (fun j => wire_signed (by unfold w;omega) j _) (small_bits (u x) 0)
        (f i).term hg]
    have hh := he i x
    unfold Condition.holds at hh
    rw [if_congr hh rfl rfl]
    dsimp only
    generalize v x i = y
    fin_cases y <;> rfl

end Formula.Bus
end CoulombDynamics.Leaf
