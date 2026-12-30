module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Selected

/-!
# Uniformly controlled segment

One Hadamard on each coin wire realizes the exact uniform superposition.
The data and signal registers, including all rejecting states, are spectators.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution Function.Embedding
open scoped Kronecker

namespace Exact

variable {W : Type} [Fintype W] [DecidableEq W]

def native (p : Code W) : Exact (Function.Embedding.refl (Bits W)) (Code.eval p) := by
  refine byColumns (A := Empty) (Code.onWires inl p) ?_
  intro x
  apply Code.onWires_column
  · exact sum_column _ _
  · intro z
    rw [rest_left]
    rfl

@[simp] theorem gates_native (p : Code W) : (native p).gates = p.length := Code.length_onWires _ _
@[simp] theorem width_native (p : Code W) : (native p).width = 0 :=
  show Fintype.card Empty = 0 from Fintype.card_eq_zero

end Exact

namespace Layout

set_option synthInstance.maxSize 1024

def coinWires (D S : Type) (p b c : ℕ) : Grid.CoinWires p b c ↪ All D S p b c where
  toFun u := .inr (.inr (.inr (.inr u)))
  inj' := by intro u v h; simpa using h

def uniform (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
    (p b c : ℕ) : Exact (encodeReg D S p b c)
      (uniformLayer (Grid.Branch (Bits D) (Bits S) p) (Grid.CoinWires p b c)) := by
  refine (Exact.native (hadamardAll _)).scatter _ (coinWires _ _ _ _ _) (Equiv.prodComm _ _) ?_ ?_ ?_
  · intro x
    rfl
  · rintro ⟨x,u⟩ ⟨y,v⟩ h
    change x = y at h
    subst y
    rw [rest_eq_iff]
    rintro (d|s|i|a|w) hn
    · rfl
    · rfl
    · rfl
    · rfl
    · exact False.elim (hn ⟨w,rfl⟩)
  · intro x y
    simp only [uniformLayer, Matrix.kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul,
      zero_mul, Equiv.prodComm_apply]
    rfl

variable (D S : Type) [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
  (p b c : ℕ)

theorem gates_uniform :
    (uniform D S p b c).gates = (p+1)+((p+1)*b+c) := by
  erw [uniform, Exact.gates_scatter, Exact.gates_native, hadamardAll_length, Grid.card_coinWires]

theorem width_uniform : (uniform D S p b c).width = 0 := by
  erw [uniform, Exact.width_scatter, Exact.width_native]

variable {D b} {A : Type} [Fintype A] [Address A] [DecidableEq A] (Q : Code (Query.Cell D A b))

def unit : Exact (encodeReg D (Fin b ⊕ A) p b c) (Grid.unit (Query.call Q) 0 (1/2) 1 p b c) :=
  let R := uniform D (Fin b ⊕ A) p b c
  (((R.adjoint (mul_eq_one_comm.mp (uniformLayer_unitary _ _))).mul (selected Q p c)).mul R).cast rfl

def unitGates (s p b c gates : ℕ) :=
  2 * ((p+1)+((p+1)*b+c)) + ((p+1) * positionGates s p b gates + (2*rejectCost p c + 5))

def unitWidth (s p b c : ℕ) := (p+1) * positionWidth s p b + (1+rejectCost p c)

theorem gates_unit :
    (unit p c Q).gates ≤ unitGates (Fintype.card (Fin b ⊕ A)) p b c Q.length := by
  have h := gates_selected Q p c
  erw [unit, Exact.gates_cast, Exact.gates_mul, Exact.gates_mul, Exact.gates_adjoint, gates_uniform, unitGates]
  omega

theorem width_unit :
    (unit p c Q).width ≤ unitWidth (Fintype.card (Fin b ⊕ A)) p b c := by
  erw [unit, Exact.width_cast, Exact.width_mul, Exact.width_mul, Exact.width_adjoint, width_uniform, zero_add, add_zero]
  exact width_selected Q p c

end Layout
end CoulombDynamics.Leaf
