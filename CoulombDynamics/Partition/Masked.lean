module

public import CoulombDynamics.Partition.Shell

/-!
# Three-call error restricted to an invariant subspace

A Hermitian contraction on the data is lifted through the exact signal
isometries. The implemented forward program need only be accurate there.
The inverse bound follows by unitarity of the two actions and commutation
of the ideal action with the lifted contraction.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Shell

open Matrix Execution
open scoped Matrix.Norms.L2Operator

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
  {P : Matrix α α ℂ} {Q X : Matrix γ γ ℂ} {A B : Matrix γ α ℂ}

omit [DecidableEq α] [DecidableEq γ] in
theorem mask_adjoint (hp : Pᴴ = P) (hq : Qᴴ = Q) (ha : Q * A = A * P) :
    Aᴴ * Q = P * Aᴴ := by
  simpa only [Matrix.conjTranspose_mul, hp, hq] using congrArg (·ᴴ) ha

omit [DecidableEq α] in
theorem mask_reflection (hp : Pᴴ = P) (hq : Qᴴ = Q) (ha : Q * A = A * P) :
    Q * reflection A = reflection A * Q := by
  rw [reflection, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul,
    Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc Q, ha, Matrix.mul_assoc,
    Matrix.mul_assoc A, mask_adjoint hp hq ha]

omit [DecidableEq α] in
theorem mask_stages (hp : Pᴴ = P) (hq : Qᴴ = Q) (hx : Q * X = X * Q)
    (ha : Q * A = A * P) (hb : Q * B = B * P) :
    Q * stage₂ X A B = stage₂ X A B * P ∧ Q * stage₃ X A B = stage₃ X A B * P := by
  have h₂ : Q * stage₂ X A B = stage₂ X A B * P := by
    rw [stage₂, ← Matrix.mul_assoc, mask_reflection hp hq hb, Matrix.mul_assoc,
      ← Matrix.mul_assoc Q, hx, Matrix.mul_assoc X, ha]
    simp only [Matrix.mul_assoc]
  have hx' := (mask_adjoint hq hq hx).symm
  refine ⟨h₂, ?_⟩
  rw [stage₃, ← Matrix.mul_assoc, Matrix.mul_neg, mask_reflection hp hq ha,
    ← Matrix.neg_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Q, hx', Matrix.mul_assoc Xᴴ, h₂]
  simp only [Matrix.mul_assoc]

variable {W : Type} [Fintype W] [DecidableEq W]

omit [DecidableEq α] in
theorem inverse_mask_error (V : Operator W) (G : Matrix (Bits W) γ ℂ)
    (hv : Vᴴ * V = 1) (hx : Xᴴ * X = 1) (hc : Q * X = X * Q) :
    ‖(Vᴴ * G - G * Xᴴ) * Q‖ = ‖(V * G - G * X) * Q‖ := by
  have hv' : V * Vᴴ = 1 := mul_eq_one_comm.mp hv
  have he : V * ((Vᴴ * G - G * Xᴴ) * Q) * X = -((V * G - G * X) * Q) := by
    rw [← Matrix.mul_assoc V, Matrix.mul_assoc _ Q, hc, ← Matrix.mul_assoc _ X Q,
      Matrix.mul_sub, ← Matrix.mul_assoc V Vᴴ, hv', Matrix.one_mul, Matrix.sub_mul,
      Matrix.mul_assoc V (G * Xᴴ), Matrix.mul_assoc G, hx, Matrix.mul_one,
      ← Matrix.neg_mul, neg_sub]
  rw [← norm_mul_isometry V _ hv, ← norm_mul_unitary _ X hx, he, norm_neg]

theorem mask_bound {g : γ ↪ Bits W} {r : ℝ} (V : Operator W)
    (ha : Aᴴ * A = 1) (hm : Q * A = A * P)
    (h : ‖(V * encode g - encode g * X) * Q‖ ≤ r) :
    ‖V * (encode g * A * P) - complete g X * (encode g * A * P)‖ ≤ r := by
  rw [Matrix.mul_assoc (encode g), ← hm]
  rw [← Matrix.mul_assoc (complete g X), complete_apply, ← Matrix.mul_assoc V,
    ← Matrix.sub_mul, ← Matrix.mul_assoc]
  exact (Matrix.l2_opNorm_mul _ _).trans (by
    simpa using mul_le_mul h (isometry_norm_le A ha) (norm_nonneg _) ((norm_nonneg _).trans h))

variable {C : Surround W} {e : α ↪ Bits W} {g : γ ↪ Bits W}
  (H : Shell C e g A B)

include H in
theorem masked_error (U : Matrix α α ℂ) (F I : Timed W)
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hx : Xᴴ * X = 1)
    (hp : Pᴴ = P) (hp' : ‖P‖ ≤ 1) (hq : Qᴴ = Q) (hc : Q * X = X * Q)
    (hma : Q * A = A * P) (hmb : Q * B = B * P)
    {r s t : ℝ}
    (hF : ‖(Program.eval F.gates * encode g - encode g * X) * Q‖ ≤ r)
    (hI : ‖(Program.eval I.gates * encode g - encode g * X) * Q‖ ≤ s)
    (hlocal : ‖threeCalls X A B * A - B * U‖ ≤ t) :
    ‖(Program.eval (C.fill F I).gates * encode e - encode e * U) * P‖ ≤ 2 * r + s + t := by
  obtain ⟨h₂,h₃⟩ := stage_grams X ha hb hx
  obtain ⟨hm₂,hm₃⟩ := mask_stages hp hq hc hma hmb
  have h₁ : C.prefix₁ (encode e * P) = encode g * A * P := by
    rw [Surround.prefix₁, ← Matrix.mul_assoc, H.enter]
  have h₂' : C.prefix₂ (encode e * P) (complete g X) = encode g * stage₂ X A B * P := by
    rw [← H.second]
    simp only [Surround.prefix₂, Surround.prefix₁, Matrix.mul_assoc]
  have h₃' : C.prefix₃ (encode e * P) (complete g X) (complete g X) =
      encode g * stage₃ X A B * P := by
    rw [← H.third]
    simp only [Surround.prefix₃, Surround.prefix₂, Surround.prefix₁, Matrix.mul_assoc]
  rw [Matrix.sub_mul, Matrix.mul_assoc (Program.eval _)]
  refine C.fill_error_distinct F I (complete g X) (complete g X) _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [h₁]
    exact mask_bound _ ha hma hF
  · rw [h₂', complete_star]
    exact mask_bound _ h₂ hm₂ ((inverse_mask_error _ _ (Program.unitary I.gates).1 hx hc).trans_le hI)
  · rw [h₃']
    exact mask_bound _ h₃ hm₃ hF
  · have he : C.exactChildren (encode e * P) (complete g X) (complete g X) =
        C.exactChildren (encode e) (complete g X) (complete g X) * P := by
      simp only [Surround.exactChildren, Surround.prefix₃, Surround.prefix₂,
        Surround.prefix₁, Matrix.mul_assoc]
    rw [he, ← Matrix.sub_mul]
    exact (Matrix.l2_opNorm_mul _ _).trans
      ((mul_le_of_le_one_right (norm_nonneg _) hp').trans ((H.ideal_error X U).trans_le hlocal))

end CoulombDynamics.Partition.Shell
