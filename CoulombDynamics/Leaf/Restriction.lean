module

public import CoulombDynamics.Leaf.Reduces

/-!
# Recovering on a reducing subspace

The two reflection circuits act on the full data register. On legal
columns the cubic has exactly the same action as if both reflections
had used the smaller encoded space. No test of the spectator records
is required at a reflection.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Execution CoulombDynamics.Partition

variable {ι κ μ σ α : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype μ] [DecidableEq μ] [Fintype σ] [DecidableEq σ] [Fintype α]

namespace Reduces

variable {E : Matrix κ ι ℂ} {X : Matrix κ κ ℂ} {Y : Matrix ι ι ℂ}
  {P : Matrix μ κ ℂ} {W : Matrix μ μ ℂ}

omit [DecidableEq κ] [DecidableEq μ] in
theorem half (h : Reduces E X Y) (he : Eᴴ * E = 1) (hw : Pᴴ * W * P = (2:ℂ)⁻¹ • X) :
    (P * E)ᴴ * W * (P * E) = (2:ℂ)⁻¹ • Y := by
  rw [Matrix.conjTranspose_mul, Matrix.mul_assoc Eᴴ Pᴴ W,
    Matrix.mul_assoc Eᴴ (Pᴴ * W), ← Matrix.mul_assoc (Pᴴ * W), hw, Matrix.smul_mul, Matrix.mul_smul,
    ← Matrix.mul_assoc, h.compress he]

theorem recover (h : Reduces E X Y) (he : Eᴴ * E = 1) (hp : Pᴴ * P = 1)
    (hu : Wᴴ * W = 1) (hw : Pᴴ * W * P = (2:ℂ)⁻¹ • X) :
    threeCalls W P P * (P * E) = threeCalls W (P * E) (P * E) * (P * E) := by
  have hc : (1 - Xᴴ * X) * E = E * (1 - Yᴴ * Y) := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one, (h.adjoint.mul h).right]
  rw [← Matrix.mul_assoc, threeCalls_apply W P P X hu hp hw,
    threeCalls_apply W (P * E) (P * E) Y hu (gram_comp P E hp he) (h.half he hw),
    Matrix.add_mul, Matrix.mul_assoc (W * P), hc, Matrix.mul_assoc P X, h.right]
  simp only [Matrix.mul_assoc]

theorem norm_le {e : ι ↪ κ} (h : Reduces (encode e) X Y) : ‖Y‖ ≤ ‖X‖ := by
  rw [← h.compress (encode_isometry _)]
  exact compression_contracts _ _

end Reduces

variable {L : ℝ} {F : ℝ → Matrix ι ι ℂ}

theorem Family.encoded_segment {d q b : ℕ} (P : Family ι α (1/2) L 1 F)
    (hL : L ≤ 2^d) (hb : q+4+d ≤ b) (V : ℕ → Counter.Call κ σ) (s₀ : σ)
    (e : ι ↪ κ) (B : ℕ → Matrix ι ι ℂ)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hr : ∀ i, Reduces (encode e) (block s₀ (V i)) (B i))
    (hB : ∀ i (hi : i < 2^b),
      ‖B i - (P.select _ (unit_mesh_mem hi)).path.matrix‖ ≤ unitError (q+4)) :
    let E := encode (e.trans (Grid.start κ s₀ (q+4) b (q+4)))
    ‖Grid.segment V s₀ (1/2) 1 (q+4) b (q+4) * E - E * ordered F 1‖ ≤ unitError q := by
  let M := Grid.approximation B (1/2) 1 (2^b) (2^(q+4)) (q+4)
  have hM : ‖M - ordered F 1‖ ≤ unitError q / 2 := by
    apply Grid.segment_error P.continuous P.skew zero_le_one le_rfl P.rate_nonneg
      (by norm_num) P.speed_nonneg hL P.speed hb
    · exact fun i _ => (hr i).norm_le.trans (block_unitary_bound s₀ (V i) (hV i))
    · intro i hi
      rw [← (P.select _ (unit_mesh_mem hi)).eval, ← smul_sub, norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (by norm_num)).trans (hB i hi)
  have hu := Grid.unit_unitary V s₀ (1/2) 1 (q+4) b (q+4) hV
  have hw := Grid.unit_block (A := 1/2) (T := 1) V s₀ (by norm_num)
    zero_le_one (by norm_num) (q+4) b (q+4)
  have hh := Reduces.approximation hr (1/2) 1 (2^b) (2^(q+4)) (q+4)
  dsimp only [Grid.segment]
  rw [encode_trans, hh.recover (encode_isometry _) (encode_isometry _) hu hw]
  exact Grid.three_call_error _ _ _ _ hu
    (gram_comp _ _ (encode_isometry _) (encode_isometry _))
    (ordered_unitary P.continuous P.skew 1).1 (hh.half (encode_isometry _) hw) hM

end CoulombDynamics.Leaf
