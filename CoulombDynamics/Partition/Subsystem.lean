module

public import CoulombDynamics.Partition.Factorization
public import CoulombDynamics.Partition.Tensor
public import CoulombDynamics.Execution.Encoding

/-!
# Local matrices in a tensor factor

The bijection specifies the two tensor factors. The compression uses any
one basis state of the spectator. Tensoring back with the identity is a
multiplicative linear map and commutes with time ordering.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Subsystem

open Matrix Execution
open scoped Matrix.Norms.L2Operator Kronecker

variable {α β γ : Type*} (e : α ≃ β × γ) (z : γ)

def sectionAt : β ↪ α :=
  ⟨fun x => e.symm (x, z), fun _ _ h => (Prod.mk.inj (e.symm.injective h)).1⟩

def slice (A : Matrix α α ℂ) : Matrix β β ℂ :=
  A.submatrix (sectionAt e z) (sectionAt e z)

theorem slice_apply (A : Matrix α α ℂ) (x y : β) :
    slice e z A x y = A (e.symm (x, z)) (e.symm (y, z)) := rfl

theorem slice_star (A : Matrix α α ℂ) : (slice e z A)ᴴ = slice e z Aᴴ :=
  conjTranspose_submatrix _ _ _

theorem slice_neg (A : Matrix α α ℂ) : slice e z (-A) = -slice e z A := rfl

theorem slice_skew {A : Matrix α α ℂ} (h : Aᴴ = -A) :
    (slice e z A)ᴴ = -slice e z A := by rw [slice_star, h, slice_neg]

def inflate [DecidableEq γ] (A : Matrix β β ℂ) : Matrix α α ℂ :=
  (A ⊗ₖ (1 : Matrix γ γ ℂ)).submatrix e e

theorem inflate_apply [DecidableEq γ] (A : Matrix β β ℂ) (x y : α) :
    inflate e A x y = if (e x).2 = (e y).2 then A (e x).1 (e y).1 else 0 := by
  simp [inflate, Matrix.kroneckerMap_apply, Matrix.one_apply]

theorem slice_inflate [DecidableEq γ] (A : Matrix β β ℂ) :
    slice e z (inflate e A) = A := by
  ext x y
  simp [slice_apply, inflate_apply]

theorem inflate_star [DecidableEq γ] (A : Matrix β β ℂ) :
    (inflate e A)ᴴ = inflate e Aᴴ := by
  rw [inflate, conjTranspose_submatrix, conjTranspose_kronecker, conjTranspose_one]
  rfl

theorem inflate_one [DecidableEq α] [DecidableEq β] [DecidableEq γ] :
    inflate e 1 = 1 := by rw [inflate, one_kronecker_one, submatrix_one_equiv]

variable [Fintype α] [Fintype β]

omit [Fintype β] in
theorem slice_encode [DecidableEq α] (A : Matrix α α ℂ) :
    slice e z A = (encode (sectionAt e z))ᴴ * A * encode (sectionAt e z) := by
  ext x y
  simp [slice, Matrix.mul_apply]

theorem slice_norm [DecidableEq α] [DecidableEq β] (A : Matrix α α ℂ) :
    ‖slice e z A‖ ≤ ‖A‖ := by
  have h := isometry_norm_le _ (encode_isometry (sectionAt e z))
  rw [slice_encode]
  refine (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_right (norm_nonneg _) h).trans ?_)
  refine (Matrix.l2_opNorm_mul _ _).trans (mul_le_of_le_one_left (norm_nonneg _) ?_)
  rw [Matrix.l2_opNorm_conjTranspose]
  exact h

def sliceL : Matrix α α ℂ →L[ℝ] Matrix β β ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := slice e z
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }

omit [Fintype β] in
theorem slice_continuous {F : ℝ → Matrix α α ℂ} (h : Continuous F) :
    Continuous (fun t => slice e z (F t)) :=
  (sliceL e z).continuous.comp h

variable [DecidableEq γ]

def inflateL : Matrix β β ℂ →L[ℝ] Matrix α α ℂ :=
  LinearMap.toContinuousLinearMap
    { toFun := inflate e
      map_add' := fun A B => by
        ext x y
        simp only [inflate_apply, Matrix.add_apply]
        split <;> simp
      map_smul' := fun r A => by
        ext x y
        simp only [inflate_apply, RingHom.id_apply, Matrix.smul_apply]
        split <;> simp }

omit [Fintype α] in
theorem inflate_sum {J : Type*} (s : Finset J) (A : J → Matrix β β ℂ) :
    inflate e (∑ j ∈ s, A j) = ∑ j ∈ s, inflate e (A j) := map_sum (inflateL e) A s

variable [Fintype γ]

theorem inflate_mul (A B : Matrix β β ℂ) :
    inflate e (A * B) = inflate e A * inflate e B := by
  simp only [inflate, submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem inflate_ordered [DecidableEq α] [DecidableEq β]
    {F : ℝ → Matrix β β ℂ} (hF : Continuous F) (hsk : ∀ s, (F s)ᴴ = -F s) (t : ℝ) :
    Frame.ordered (fun s => inflate e (F s)) t = inflate e (Frame.ordered F t) := by
  have hc : Continuous (fun s => inflate e (F s)) := (inflateL e).continuous.comp hF
  have hs (s : ℝ) : (inflate e (F s))ᴴ = -inflate e (F s) := by
    rw [inflate_star, hsk]
    exact map_neg (inflateL e) _
  have hd (s : ℝ) : HasDerivAt (fun u => inflate e (Frame.ordered F u))
      (inflate e (F s) * inflate e (Frame.ordered F s)) s := by
    rw [← inflate_mul]
    exact (inflateL e).hasFDerivAt.comp_hasDerivAt s (Frame.ordered_deriv hF s)
  simpa [inflate_one] using (ColorWord.ordered_initial hc hs hd t).symm

end CoulombDynamics.Partition.Subsystem
