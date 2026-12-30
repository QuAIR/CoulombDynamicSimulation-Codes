module

public import CoulombDynamics.Execution.Registers
public import QuantumAlg.Util.Matrix.Trace.Norm

/-!
# Reduced states and trace distance

The distance is one half of the trace norm. Observational equivalence on
the original data wires places no conditions on the discarded workspace.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion
open scoped ComplexConjugate Classical

variable {U V W : Type} [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W]

def fiber (e : U ↪ W) (ψ : Bits W → ℂ) (z : Bits (Outside e)) : Bits U → ℂ :=
  fun x => ψ ((separate e).symm (x,z))

def marginal (e : U ↪ W) (ψ : Bits W → ℂ) : Operator U :=
  Matrix.of fun x y => ∑ z, fiber e ψ z x * conj (fiber e ψ z y)

def distance (e : U ↪ W) (ψ φ : Bits W → ℂ) : ℝ :=
  traceNorm (marginal e ψ - marginal e φ) / 2

omit [Fintype U] [DecidableEq U] [Fintype W] [DecidableEq W] in
theorem separate_overwrite (e : U ↪ W) (x : Bits U) (z : Bits (Outside e)) (y : Bits U) :
    overwrite e y ((separate e).symm (x,z)) = (separate e).symm (y,z) := by
  apply (separate e).injective
  rw [Equiv.apply_symm_apply]
  apply Prod.ext
  · exact overwrite_comp _ _ _
  · change rest e (overwrite e y ((separate e).symm (x,z))) = z
    rw [rest_overwrite]
    exact congrArg Prod.snd ((separate e).apply_symm_apply (x,z))

theorem fiber_action (e : U ↪ W) (A : Operator U) (ψ : Bits W → ℂ)
    (z : Bits (Outside e)) : fiber e (place e A *ᵥ ψ) z = A *ᵥ fiber e ψ z := by
  funext x
  rw [fiber, place_mulVec]
  have h : (separate e).symm (x,z) ∘ e = x :=
    congrArg Prod.fst ((separate e).apply_symm_apply (x,z))
  simp only [h, separate_overwrite]
  rfl

theorem pair_fibers (e : U ↪ W) (ψ φ : Bits W → ℂ) :
    pair ψ φ = ∑ z, pair (fiber e ψ z) (fiber e φ z) := by
  rw [← pair_reindex (separate e).symm]
  simp only [pair, Fintype.sum_prod_type, Function.comp_apply, fiber]
  rw [Finset.sum_comm]

theorem marginal_test (e : U ↪ W) (ψ : Bits W → ℂ) (A : Operator U) :
    (A * marginal e ψ).trace = pair ψ (place e A *ᵥ ψ) := by
  rw [pair_fibers e]
  simp_rw [fiber_action]
  simp only [trace, diag_apply, Matrix.mul_apply, marginal, Matrix.of_apply, Finset.mul_sum,
    pair, Matrix.mulVec, dotProduct]
  rw [Finset.sum_comm (f := fun z i => ∑ j, conj (fiber e ψ z i) * (A i j * fiber e ψ z j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem marginal_difference (e : U ↪ W) (ψ φ : Bits W → ℂ) (A : Operator U) :
    (A * (marginal e ψ - marginal e φ)).trace =
      pair ψ (place e A *ᵥ ψ) - pair φ (place e A *ᵥ φ) := by
  rw [mul_sub, trace_sub, marginal_test, marginal_test]

theorem test_le_distance (e : U ↪ W) (ψ φ : Bits W → ℂ) {A : Operator U}
    (ha : A ∈ unitaryGroup _ ℂ) :
    (pair ψ (place e A *ᵥ ψ) - pair φ (place e A *ᵥ φ)).re ≤ 2 * distance e ψ φ := by
  have hu : Aᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change Aᴴ * Aᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact ha.1
  have h := re_trace_unitary_conjTranspose_mul_le_traceNorm
    (marginal e ψ - marginal e φ) ⟨Aᴴ,hu⟩
  simp only [conjTranspose_conjTranspose] at h
  rw [← marginal_difference, distance, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact h

theorem distance_symm (e : U ↪ W) (ψ φ : Bits W → ℂ) :
    distance e ψ φ = distance e φ ψ := by rw [distance, distance, ← neg_sub, traceNorm_neg]

theorem distance_nonneg (e : U ↪ W) (ψ φ : Bits W → ℂ) : 0 ≤ distance e ψ φ :=
  div_nonneg (traceNorm_nonneg _) (by norm_num)

theorem amp_pair_le {ι : Type*} [Fintype ι] (ψ φ : ι → ℂ) :
    ‖pair ψ φ‖ ≤ ampNorm ψ * ampNorm φ := by
  rw [pair_euclidean]
  exact norm_inner_le_norm _ _

theorem pair_diff_le {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ φ : ι → ℂ)
    (hψ : ampNorm ψ = 1) (hφ : ampNorm φ = 1)
    {A : Matrix ι ι ℂ} (ha : A ∈ unitaryGroup _ ℂ) :
    (pair ψ (A *ᵥ ψ) - pair φ (A *ᵥ φ)).re ≤ 2 * ampNorm (ψ - φ) := by
  have he : pair ψ (A *ᵥ ψ) - pair φ (A *ᵥ φ) =
      pair (ψ - φ) (A *ᵥ ψ) + pair φ (A *ᵥ (ψ - φ)) := by
    rw [pair_sub_left, mulVec_sub, pair_sub_right]
    abel
  rw [he]
  refine (Complex.re_le_norm _).trans <| (norm_add_le _ _).trans
    ((add_le_add (amp_pair_le _ _) (amp_pair_le _ _)).trans ?_)
  rw [ampNorm_unitary ha, ampNorm_unitary ha, hψ, hφ, mul_one, one_mul, two_mul]

theorem distance_le_joint (e : U ↪ W) (ψ φ : Bits W → ℂ)
    (hψ : ampNorm ψ = 1) (hφ : ampNorm φ = 1) :
    distance e ψ φ ≤ ampNorm (ψ - φ) := by
  let u := polarUnitary (marginal e ψ - marginal e φ)
  have hu : u.valᴴ ∈ unitaryGroup _ ℂ := by
    rw [mem_unitaryGroup_iff]
    change u.valᴴ * u.valᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact u.property.1
  rw [distance, div_le_iff₀ (by norm_num : (0:ℝ) < 2), traceNorm_eq_re_trace_polarUnitary,
    marginal_difference, mul_comm]
  exact pair_diff_le ψ φ hψ hφ (place_unitary e hu)

theorem marginal_untouched (e : U ↪ W) (p : Program W)
    (h : ∀ i, e i ∉ Program.support p) (ψ : Bits W → ℂ) :
    marginal e (Program.eval p *ᵥ ψ) = marginal e ψ := by
  have ht (A : Operator U) : (A * marginal e (Program.eval p *ᵥ ψ)).trace =
      (A * marginal e ψ).trace := by
    rw [marginal_test, marginal_test, mulVec_mulVec, (Program.avoids_commute p e h A).eq,
      ← mulVec_mulVec, pair_unitary (Program.unitary p)]
  ext x y
  simpa [Matrix.trace_single_mul] using ht (single y x 1)

end CoulombDynamics.Execution
