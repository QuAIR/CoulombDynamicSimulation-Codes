module

public import CoulombDynamics.Partition.SurroundSignal

/-!
# Error transfer from a physical three-call circuit

The two physical calls can use different program lists. They agree on the
logical operation and need an accuracy guarantee only on the encoded joint
signal, which includes the arbitrary parent label and seed.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Matrix Execution
open scoped Matrix.Norms.L2Operator

variable {W α γ : Type} [Fintype W] [DecidableEq W]
  [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]

structure Shell (C : Surround W) (e : α ↪ Bits W) (g : γ ↪ Bits W)
    (A B : Matrix γ α ℂ) : Prop where
  enter : Program.eval C.enter.gates * encode e = encode g * A
  intermediate : Program.eval C.toInverse.gates * encode g = encode g * reflection B
  last : Program.eval C.toLast.gates * encode g = encode g * -reflection A
  leave : (Program.eval C.leave.gates)ᴴ * encode e = encode g * B

namespace Shell

variable {C : Surround W} {e : α ↪ Bits W} {g : γ ↪ Bits W} {A B : Matrix γ α ℂ}
  (H : Shell C e g A B) (X : Matrix γ γ ℂ)

def stage₂ (X : Matrix γ γ ℂ) (A B : Matrix γ α ℂ) := reflection B * (X * A)
def stage₃ (X : Matrix γ γ ℂ) (A B : Matrix γ α ℂ) :=
  -reflection A * (Xᴴ * stage₂ X A B)

include H

omit [DecidableEq α] in
theorem first : C.prefix₁ (encode e) = encode g * A := H.enter

omit [DecidableEq α] in
theorem second : C.prefix₂ (encode e) (complete g X) = encode g * stage₂ X A B := by
  rw [Surround.prefix₂, H.first, ← Matrix.mul_assoc (complete g X), complete_apply,
    Matrix.mul_assoc, ← Matrix.mul_assoc, H.intermediate, Matrix.mul_assoc]
  rfl

omit [DecidableEq α] in
theorem third : C.prefix₃ (encode e) (complete g X) (complete g X) =
    encode g * stage₃ X A B := by
  rw [Surround.prefix₃, H.second, ← Matrix.mul_assoc (complete g X)ᴴ,
    complete_star, complete_apply, Matrix.mul_assoc, ← Matrix.mul_assoc,
    H.last, Matrix.mul_assoc]
  rfl

omit [DecidableEq α] in
theorem exact_result :
    (Program.eval C.leave.gates)ᴴ * C.exactChildren (encode e) (complete g X) (complete g X) =
      encode g * (threeCalls X A B * A) := by
  have hu : (Program.eval C.leave.gates)ᴴ * Program.eval C.leave.gates = 1 :=
    (Program.unitary _).1
  rw [Surround.exactChildren, ← Matrix.mul_assoc, hu, Matrix.one_mul, H.third,
    ← Matrix.mul_assoc (complete g X), complete_apply]
  simp only [Matrix.mul_assoc, stage₃, stage₂, threeCalls]

theorem ideal_error (U : Matrix α α ℂ) :
    ‖C.exactChildren (encode e) (complete g X) (complete g X) - encode e * U‖ =
      ‖threeCalls X A B * A - B * U‖ := by
  have hu : ((Program.eval C.leave.gates)ᴴ)ᴴ * (Program.eval C.leave.gates)ᴴ = 1 := by
    rw [Matrix.conjTranspose_conjTranspose]
    exact (Program.unitary _).2
  rw [← norm_mul_isometry _ _ hu, Matrix.mul_sub, H.exact_result,
    ← Matrix.mul_assoc (Program.eval C.leave.gates)ᴴ, H.leave, Matrix.mul_assoc,
    ← Matrix.mul_sub, norm_mul_isometry _ _ (encode_isometry g)]

omit H in
theorem stage_grams (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hx : Xᴴ * X = 1) :
    (stage₂ X A B)ᴴ * stage₂ X A B = 1 ∧ (stage₃ X A B)ᴴ * stage₃ X A B = 1 := by
  have h₂ := gram_comp _ _ (reflection_unitary B hb) (gram_comp _ _ hx ha)
  have hx' : (Xᴴ)ᴴ * Xᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact mul_eq_one_comm.mp hx
  have hn : (-reflection A)ᴴ * -reflection A = 1 := by simp [reflection_unitary A ha]
  exact ⟨h₂, gram_comp _ _ hn (gram_comp _ _ hx' h₂)⟩

omit H in
theorem prefix_bound (p : Timed W) (Y : Matrix γ α ℂ) (hy : Yᴴ * Y = 1)
    {r : ℝ} (h : ‖Program.eval p.gates * encode g - encode g * X‖ ≤ r) :
    ‖Program.eval p.gates * (encode g * Y) - complete g X * (encode g * Y)‖ ≤ r := by
  rw [← Matrix.mul_assoc (complete g X), complete_apply, Matrix.mul_assoc (encode g)]
  exact restrict_clean_error _ _ _ _ hy h

theorem error (U : Matrix α α ℂ) (F I : Timed W)
    (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1) (hx : Xᴴ * X = 1)
    {r s t : ℝ}
    (hF : ‖Program.eval F.gates * encode g - encode g * X‖ ≤ r)
    (hI : ‖Program.eval I.gates * encode g - encode g * X‖ ≤ s)
    (hlocal : ‖threeCalls X A B * A - B * U‖ ≤ t) :
    ‖Program.eval (C.fill F I).gates * encode e - encode e * U‖ ≤ 2 * r + s + t := by
  obtain ⟨h₂, h₃⟩ := stage_grams X ha hb hx
  refine C.fill_error_distinct F I (complete g X) (complete g X) _ _ _ _ _ ?_ ?_ ?_ ?_
  · rw [H.first]
    exact prefix_bound X F _ ha hF
  · rw [H.second, ← Matrix.mul_assoc (complete g X)ᴴ, complete_star, complete_apply,
      Matrix.mul_assoc (encode g)]
    apply restrict_clean_error _ _ _ _ h₂
    rw [inverse_clean_error _ _ _ (Program.unitary _).1 hx]
    exact hI
  · rw [H.third]
    exact prefix_bound X F _ h₃ hF
  · rw [H.ideal_error]
    exact hlocal

end Shell

end CoulombDynamics.Partition
