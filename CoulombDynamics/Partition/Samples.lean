module

public import CoulombDynamics.Partition.OuterMask

/-!
# The outer circuit with actual seed words

Every coefficient is represented by the binary coordinates used by the
field circuit. The signed mean is the matrix occurring in the analytic
estimate with the load rejection included.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed.BinaryField

open Matrix Execution ColorWord SignalPlan
open scoped Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable (D : BinaryField) {V α I : Type} [Fintype V] [DecidableEq V]
  [Fintype α] [DecidableEq α] {Q P B A K : ℕ} [NeZero B] [NeZero A]

abbrev Coords (Q P : ℕ) := Fin (2 * Q * P) × Fin D.digits

def samples (Q P B A K : ℕ) [NeZero B] [NeZero A]
    (z : V → D.carrier) (R T : ℝ) (G : Table V α)
    (j : Fin K) (a : D.SeedBits Q P) :=
  branch Q P (colorNode B A j.val) D.index z R T G (D.coefficients (2 * Q * P) a)

omit [DecidableEq V] in
theorem samples_average (z : V → D.carrier) (R T : ℝ) (G : Table V α) :
    average B A (D.samples Q P B A K z R T G) = nodeMatrix B A K Q P D.index z R T G := by
  unfold average nodeMatrix
  refine Finset.sum_congr rfl fun i _ => ?_
  let e := D.coefficients (2 * Q * P)
  rw [mean_apply, mean_apply, Fintype.card_congr e]
  exact congrArg (weight B A K i.val • ·) (congrArg (_ • ·) (Fintype.sum_equiv e _ _ (fun _ => rfl)))

omit [DecidableEq V] in
theorem samples_unitary (z : V → D.carrier) (R T : ℝ) {G : Table V α} (hg : Smooth G)
    (j : Fin K) (a : D.SeedBits Q P) :
    D.samples Q P B A K z R T G j a ∈ Matrix.unitaryGroup α ℂ :=
  branch_unitary _ _ _ _ _ _ _ hg _

omit [NeZero A] [DecidableEq V] in
theorem outer_node_error [Fintype I] [DecidableEq I] (hB : 2 ≤ B) (hK : 0 < K)
    (z : V → D.carrier) (R T : ℝ) {G : Table V α} (hg : Smooth G)
    (e : α ↪ Bits I) (H : Matrix α α ℂ) (hh : Hᴴ = H) (hh' : ‖H‖ ≤ 1)
    (hc : ∀ j a, H * D.samples Q P B 64 K z R T G j a = D.samples Q P B 64 K z R T G j a * H)
    (F : Timed (Bank I (D.Coords Q P) K)) {r t : ℝ}
    (hF : ‖(Program.eval F.gates * encode (cleanJoint e (D.Coords Q P) K) -
      encode (cleanJoint e (D.Coords Q P) K) * plain (D.samples Q P B 64 K z R T G)) *
      mask H (D.Coords Q P) K‖ ≤ r)
    (he : ‖nodeMatrix B 64 K Q P D.index z R T G - path G T‖ ≤ t) :
    ‖(Program.eval (outerCircuit hB hK F).gates * encode (cleanBlank e (D.Coords Q P) K) -
      encode (cleanBlank e (D.Coords Q P) K) * path G T) * H‖ ≤
      3 * r + t * Real.sqrt (3 + t) :=
  outer_masked_error hB hK e _ (D.samples_unitary z R T hg) H hh hh' hc F _ (hg.path_unitary T).1
    hF (by rw [D.samples_average]; exact he)

end CoulombDynamics.Partition.Seed.BinaryField
