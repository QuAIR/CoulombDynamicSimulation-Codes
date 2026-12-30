module

public import CoulombDynamics.Execution.Basis

/-!
# Placing a general superposition on selected physical wires
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix

variable {U W : Type} {α : Type*} [Fintype α] [Fintype U] [DecidableEq U]
    [Fintype W] [DecidableEq W]

theorem place_column (e : U ↪ W) (A : Operator U) (x : Bits W) (ys : α → Bits W)
    (c : α → ℂ) (h : A *ᵥ ket (x ∘ e) = ∑ z, c z • ket (ys z ∘ e))
    (hr : ∀ z, rest e (ys z) = rest e x) :
    place e A *ᵥ ket x = ∑ z, c z • ket (ys z) := by
  classical
  funext w
  have he := congrFun h (w ∘ e)
  rw [mulVec_ket, Finset.sum_apply] at he
  rw [mulVec_ket, place_apply, he, Finset.sum_mul, Finset.sum_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Pi.smul_apply, Pi.smul_apply, ket_apply, ket_apply]
  by_cases hw : w = ys z
  · subst w
    simp [hr]
  rw [ite_eq_right hw,smul_zero]
  by_cases hn : rest e w = rest e x
  · have hd : w ∘ e ≠ ys z ∘ e := fun hh => hw (bits_ext e hh (hn.trans (hr z).symm))
    rw [ite_eq_right hd,smul_zero,zero_mul]
  · rw [ite_eq_right hn,mul_zero]

theorem Code.onWires_column (e : U ↪ W) (p : Code U) (x : Bits W) (ys : α → Bits W)
    (c : α → ℂ) (h : Code.eval p *ᵥ ket (x ∘ e) = ∑ z, c z • ket (ys z ∘ e))
    (hr : ∀ z, rest e (ys z) = rest e x) :
    Code.eval (Code.onWires e p) *ᵥ ket x = ∑ z, c z • ket (ys z) := by
  rw [Code.eval_onWires]
  exact place_column _ _ _ _ _ h hr

theorem sum_column {β : Type*} [Fintype β] [DecidableEq β] (M : Matrix β β ℂ) (y : β) :
    M *ᵥ ket y = ∑ z, M z y • ket z := by
  funext z
  simp [Finset.sum_apply, ket_apply]

end CoulombDynamics.Execution
