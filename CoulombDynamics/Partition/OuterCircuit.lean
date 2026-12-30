module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.PhysicalSigns

/-!
# Full-width outer circuit

The amplitude one-half choice makes the active tag certain. Each of the
three routed selections uses the full static table. The cost formulas
are for the compiled list itself and its given parallel schedule.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.SignalPlan

open Matrix Execution ColorWord
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {D S α : Type} {K A B : ℕ} [Fintype S] [Address S] [DecidableEq S] [DecidableEq D]

def outerCircuit (hB : 2 ≤ B) (hK : 0 < K) (P : Timed (Bank D S K)) :=
  (outer hB hK).circuit (withSign P) (withSign P)

theorem outer_gates (hB : 2 ≤ B) (hK : 0 < K) (P : Timed (Bank D S K)) :
    (outerCircuit hB hK P).gates.length ≤
      3 * P.gates.length + 26 * Fintype.card S + 101 * K + 161 := by
  have h := withSign_length P
  exact ((outer hB hK).circuit_gates (withSign P) (withSign P)).trans (by omega)

theorem outer_depth (hB : 2 ≤ B) (hK : 0 < K) (P : Timed (Bank D S K)) :
    (outerCircuit hB hK P).depth ≤
      3 * P.depth + 26 * Fintype.card S + 101 * K + 161 := by
  have h := withSign_depth P
  exact ((outer hB hK).circuit_depth (withSign P) (withSign P)).trans (by omega)

variable [Fintype D] [Fintype α] [DecidableEq α]

def average (B A : ℕ) (W : Fin K → Bits S → Matrix α α ℂ) :=
  ∑ j, weights B A K j • mean (Bits S) _ (W j)

theorem outer_error (hB : 2 ≤ B) (hK : 0 < K) (e : α ↪ Bits D)
    (W : Fin K → Bits S → Matrix α α ℂ)
    (hw : ∀ j z, W j z ∈ Matrix.unitaryGroup α ℂ) (P : Timed (Bank D S K))
    (U : Matrix α α ℂ) (hu : Uᴴ * U = 1) {r t : ℝ}
    (hP : ‖Program.eval P.gates * encode (cleanJoint e S K) -
      encode (cleanJoint e S K) * plain W‖ ≤ r)
    (he : ‖average B 64 W - U‖ ≤ t) :
    ‖Program.eval (outerCircuit hB hK P).gates * encode (cleanBlank e S K) -
      encode (cleanBlank e S K) * U‖ ≤ 3 * r + t * Real.sqrt (3 + t) := by
  have hs := (withSign_error hB (show 2 ≤ 64 by decide) e W P).trans_le hP
  rw [show 3 * r = 2 * r + r by ring]
  let L := outer hB hK
  exact L.circuit_error e _ _ (doubleSelect L.coeff W) (average B 64 W) U le_rfl
    (show (1/2 : ℝ) ≤ 1 by norm_num) (show (1 : ℝ) = forwardShare (1/2) by
      norm_num [forwardShare]) (doubleSelect_unitary _ _ hw)
    (doubleSelect_block L.coeff W L.scale L.nonneg L.fits) hu hs hs he

end CoulombDynamics.Partition.SignalPlan
