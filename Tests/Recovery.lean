import Results

/-! An exact four-dimensional instance of the three-call reconstruction. -/

noncomputable section
namespace CoulombDynamics.Tests.Recovery

open Execution Matrix
open scoped Matrix.Norms.L2Operator

def zero : Unit ↪ Fin 4 := ⟨fun _ => 0, fun _ _ _ => Subsingleton.elim _ _⟩

def W : Matrix (Fin 4) (Fin 4) ℂ :=
  (2 : ℂ)⁻¹ • !![1,1,1,1; 1,-1,1,-1; 1,1,-1,-1; 1,-1,-1,1]

set_option maxHeartbeats 1000000 in
theorem unitary : Wᴴ * W = 1 := by
  have hc : (starRingEnd ℂ) 2 = 2 := by
    simpa using map_ofNat (starRingEnd ℂ) 2
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [hc, W, Matrix.mul_apply, Fin.sum_univ_succ, Matrix.one_apply]

theorem block : (encode zero)ᴴ * W * encode zero = (2:ℂ)⁻¹ • (1 : Matrix Unit Unit ℂ) := by
  ext i j
  cases i
  cases j
  have hz (x : Unit) : zero x = 0 := rfl
  norm_num [Matrix.mul_apply, W, hz, Fin.sum_univ_succ]

theorem clean : Partition.threeCalls W (encode zero) (encode zero) * encode zero = encode zero := by
  have h := Partition.recover_half W (encode zero) 1 1 0 unitary
    (encode_isometry _) block (by simp) (by simp)
  simpa [sub_eq_zero] using h

end CoulombDynamics.Tests.Recovery
