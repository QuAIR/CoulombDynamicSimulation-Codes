module

public import CoulombDynamics.Leaf.Layout
public import CoulombDynamics.Leaf.Padded

/-!
# Placing each sorted call on the physical branch register

Coin-controlled calls leave the counter and the rejection bit alone.
The matrix lift is multiplicative; this allows the realization of a
whole list to be obtained by exact-code composition.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution Function.Embedding
open scoped Kronecker

namespace Layout

set_option synthInstance.maxSize 1024

variable {D S A : Type} [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S]
  [Fintype A] [DecidableEq A] {p b c : ℕ}

abbrev JMat (D S : Type) (p : ℕ) :=
  Matrix (Joint D S p) (Joint D S p) ℂ

def lift (M : Query.Coin p b c → JMat D S p) :
    Matrix (Reg D S p b c) (Reg D S p b c) ℂ :=
  blockDiagonal fun u => M u ⊗ₖ (1 : QubitOp)

omit [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] in
theorem lift_entry (M : Query.Coin p b c → JMat D S p) (x y : Reg D S p b c) :
    lift M x y = if x.2 = y.2 ∧ x.1.2 = y.1.2 then M x.2 x.1.1 y.1.1 else 0 := by
  rw [lift, Matrix.blockDiagonal_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
  simp only [mul_ite, mul_one, mul_zero, ite_and]

theorem lift_mul (M N : Query.Coin p b c → JMat D S p) :
    lift M * lift N = lift (fun u => M u * N u) := by
  rw [lift, lift, ← Matrix.blockDiagonal_mul, lift]
  congr 1
  funext u
  rw [← Matrix.mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq D] [DecidableEq S] in
@[simp] theorem lift_one :
    lift (fun _ : Query.Coin p b c => (1 : JMat D S p)) = 1 := by
  simp only [lift, Matrix.one_kronecker_one]
  exact Matrix.blockDiagonal_one

def stepIndex (D S : Type) (p b c : ℕ) :
    Reg D S p b c ≃ ((Bits D × Bits S) × Query.Coin p b c) × Fin (Grid.capacity p) × Bit where
  toFun x := ((x.1.1.1,x.2),x.1.1.2,x.1.2)
  invFun x := (((x.1.1,x.2.1),x.2.2),x.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def stepWires (D S : Type) (p b c : ℕ) :
    (Grid.CoinWires p b c ⊕ D ⊕ S) ↪ All D S p b c where
  toFun
    | .inl u => .inr (.inr (.inr (.inr u)))
    | .inr (.inl d) => .inl d
    | .inr (.inr s) => .inr (.inl s)
  inj' := by rintro (u|d|s) (u'|d'|s') h <;> simp_all

variable (M : Query.Coin p b c → Counter.Call (Bits D) (Bits S))

omit [Fintype D] [DecidableEq D] [Fintype S] [DecidableEq S] in
theorem step_entry (x y : Reg D S p b c) :
    lift (fun u => Counter.call (Grid.capacity p) (M u)) x y =
      if (stepIndex D S p b c x).2 = (stepIndex D S p b c y).2
      then blockDiagonal M (stepIndex D S p b c x).1 (stepIndex D S p b c y).1 else 0 := by
  simp only [lift_entry, Counter.call, Matrix.blockDiagonal_apply, stepIndex, Equiv.coe_fn_mk,
    Prod.mk.injEq]
  split_ifs <;> first | rfl | tauto

variable (Q : Code (Query.Cell D A b)) (i : Fin (p+1)) (c : ℕ)

def step :
    Exact (encodeReg D (Fin b ⊕ A) p b c)
      (lift (fun u => Counter.call (Grid.capacity p) (Query.selectedWord Q i u))) := by
  refine (Query.step Q i c).scatter _ (stepWires _ _ _ _ _) (stepIndex _ _ _ _ _)
    ?_ ?_ (step_entry _)
  · intro x
    funext j
    rcases j with _|_|_ <;> rfl
  · intro x y h
    rw [rest_eq_iff]
    rintro (d|s|j|f|u) hn
    · exact False.elim (hn ⟨.inr (.inl d),rfl⟩)
    · exact False.elim (hn ⟨.inr (.inr s),rfl⟩)
    · exact congrFun (congrArg (counter p) (congrArg Prod.fst h)) j
    · exact congrArg (fun z : Fin (Grid.capacity p) × Bit => z.2) h
    · exact False.elim (hn ⟨.inl u,rfl⟩)

theorem gates_step : (step Q i c).gates ≤ Query.stepBound p b Q.length := by
  rw [step, Exact.gates_scatter]
  exact Query.gates_step _ _ _

theorem width_step : (step Q i c).width ≤ 1 + b + Workspace.Sampling.stepCost p b :=
  Query.width_step Q i c

end Layout
end CoulombDynamics.Leaf
