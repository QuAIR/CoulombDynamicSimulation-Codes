module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.SignalMask

/-!
# Exact outer selection with borrowed work wires

The mask applies only to the data register. The preparation, testing,
inverse call and unpreparation are certified on the full signal bank.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.SignalPlan

open Matrix Execution ColorWord
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {D S α : Type} {K B : ℕ} [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]
  [Fintype D] [Fintype α] [DecidableEq α]

theorem outer_masked_error (hB : 2 ≤ B) (hK : 0 < K) (e : α ↪ Bits D)
    (W : Fin K → Bits S → Matrix α α ℂ)
    (hw : ∀ j z, W j z ∈ Matrix.unitaryGroup α ℂ)
    (P : Matrix α α ℂ) (hp : Pᴴ = P) (hp' : ‖P‖ ≤ 1)
    (hc : ∀ j z, P * W j z = W j z * P)
    (F : Timed (Bank D S K)) (U : Matrix α α ℂ) (hu : Uᴴ * U = 1) {r t : ℝ}
    (hF : ‖(Program.eval F.gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * plain W) * mask P S K‖ ≤ r)
    (he : ‖average B 64 W - U‖ ≤ t) :
    ‖(Program.eval (outerCircuit hB hK F).gates * encode (cleanBlank e S K) -
      encode (cleanBlank e S K) * U) * P‖ ≤ 3 * r + t * Real.sqrt (3 + t) := by
  have hs := (withSign_mask hB (show 2 ≤ 64 by decide) e W F P).trans_le hF
  rw [show 3 * r = 2 * r + r by ring]
  let L := outer hB hK
  have hv := doubleSelect_unitary L.coeff W hw
  refine (L.shell e).masked_error U (withSign F) (withSign F)
    (L.input_gram _ _ _) (L.input_gram _ _ _) (controlled_unitary _ hv)
    hp hp' (mask_self _ hp) (mask_controlled P _ _ hc) (mask_input P false) (mask_input P true)
    hs hs ?_
  have hq : L.active.val = forwardShare L.scale := by
    norm_num [L, outer, forwardShare]
  simp only [input, hq, Bool.false_eq_true, ite_false, ite_true]
  exact (clean_recovery _ _ (average B 64 W) U _ t le_rfl
    (show (1/2 : ℝ) ≤ 1 by norm_num) hv (doubleInput_gram _ _ L.nonneg L.fits)
    (doubleSelect_block L.coeff W L.scale L.nonneg L.fits) hu he).1

end CoulombDynamics.Partition.SignalPlan
