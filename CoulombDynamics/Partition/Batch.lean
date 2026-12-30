module

public import CoulombDynamics.Partition.Bypass
import Mathlib.Tactic.Linarith

/-!
# Simultaneous recovery

A batch is assembled from disjoint three-call recoveries. Its two intermediate
reflections are products of local reflections. Replacing either by one global
reflection would give different prefixes.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

/-- Data embedding, ideal output, three-call circuit and active load. -/
structure Batch (ι κ : Type*) where
  input : Matrix κ ι ℂ
  target : Matrix κ ι ℂ
  call : Matrix κ κ ℂ
  afterFirst : Matrix κ κ ℂ
  beforeThird : Matrix κ κ ℂ
  load : κ → ℕ

namespace Batch

variable {ι κ μ ν : Type*}

def tensor (A : Batch ι κ) (B : Batch μ ν) : Batch (ι × μ) (κ × ν) where
  input := A.input ⊗ₖ B.input
  target := A.target ⊗ₖ B.target
  call := A.call ⊗ₖ B.call
  afterFirst := A.afterFirst ⊗ₖ B.afterFirst
  beforeThird := A.beforeThird ⊗ₖ B.beforeThird
  load := addLoad A.load B.load

variable [Fintype κ]

/-- Ideal prefix of the *uncapped*, actual local solvers before call two. -/
def second (A : Batch ι κ) := A.afterFirst * (A.call * A.input)

/-- Uncapped prefix before call three. -/
def third (A : Batch ι κ) := A.beforeThird * (A.callᴴ * A.second)

def output (A : Batch ι κ) := A.call * A.third

theorem tensor_second [Fintype ν] (A : Batch ι κ) (B : Batch μ ν) :
    (A.tensor B).second = A.second ⊗ₖ B.second := by
  simp only [second, tensor, ← Matrix.mul_kronecker_mul]

theorem tensor_third [Fintype ν] (A : Batch ι κ) (B : Batch μ ν) :
    (A.tensor B).third = A.third ⊗ₖ B.third := by
  rw [third, tensor_second]
  simp only [tensor, third, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]

theorem tensor_output [Fintype ν] (A : Batch ι κ) (B : Batch μ ν) :
    (A.tensor B).output = A.output ⊗ₖ B.output := by
  rw [output, tensor_third]
  simp only [tensor, output, ← Matrix.mul_kronecker_mul]

variable [DecidableEq κ] [Fintype ι] [DecidableEq ι]

/-- One item in a batch. Each activation label stays outside the controlled call. -/
def single (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (U : Matrix ι ι ℂ)
    (a : ℝ) (v : ℕ) : Batch ι (κ × Fin 4) where
  input := tagged E (forwardShare a) 1
  target := tagged E (forwardShare a) 2 * U
  call := controlled W
  afterFirst := reflection (tagged E (forwardShare a) 2)
  beforeThird := -reflection (tagged E (forwardShare a) 1)
  load := labelLoad v

/-- Inductive invariant of a product, established from the local block promises
and preserved by tensor. It is independent of which joint state is supplied. -/
structure Bounds (A : Batch ι κ) (a h w : ℝ) (S : ℕ) (err : ℝ) : Prop where
  input_gram : A.inputᴴ * A.input = 1
  target_gram : A.targetᴴ * A.target = 1
  call_gram : A.callᴴ * A.call = 1
  first_gram : A.afterFirstᴴ * A.afterFirst = 1
  third_gram : A.beforeThirdᴴ * A.beforeThird = 1
  load_bound : ∀ i, A.load i ≤ S
  preserves : PreservesLoad A.call A.load
  first_moment : HasMoment A.input A.load (forwardShare a + h) w S
  second_moment : HasMoment A.second A.load (inverseShare a + h) w S
  third_moment : HasMoment A.third A.load (forwardShare a + h) w S
  error : ‖A.output - A.target‖ ≤ err

theorem Bounds.adjoint {A : Batch ι κ} {a h w err : ℝ} {S : ℕ} (ha : Bounds A a h w S err) :
    (A.callᴴ)ᴴ * A.callᴴ = 1 := by
  rw [Matrix.conjTranspose_conjTranspose]
  exact mul_eq_one_comm.mp ha.call_gram

theorem Bounds.output_gram {A : Batch ι κ} {a h w err : ℝ} {S : ℕ} (ha : Bounds A a h w S err) :
    A.outputᴴ * A.output = 1 :=
  gram_comp _ _ ha.call_gram (gram_comp _ _ ha.third_gram (gram_comp _ _ ha.adjoint
    (gram_comp _ _ ha.first_gram (gram_comp _ _ ha.call_gram ha.input_gram))))

theorem Bounds.tensor [DecidableEq μ] [Fintype μ] [DecidableEq ν] [Fintype ν]
    {A : Batch ι κ} {B : Batch μ ν} {a h w r s : ℝ} {S T : ℕ}
    (ha : Bounds A a h w S r) (hb : Bounds B a h w T s) :
    Bounds (A.tensor B) a h w (S + T) (r + s) where
  input_gram := tensor_gram _ _ ha.input_gram hb.input_gram
  target_gram := tensor_gram _ _ ha.target_gram hb.target_gram
  call_gram := tensor_gram _ _ ha.call_gram hb.call_gram
  first_gram := tensor_gram _ _ ha.first_gram hb.first_gram
  third_gram := tensor_gram _ _ ha.third_gram hb.third_gram
  load_bound i := Nat.add_le_add (ha.load_bound i.1) (hb.load_bound i.2)
  preserves := ha.preserves.tensor hb.preserves
  first_moment := ha.first_moment.tensor hb.first_moment
  second_moment := by rw [tensor_second]; exact ha.second_moment.tensor hb.second_moment
  third_moment := by rw [tensor_third]; exact ha.third_moment.tensor hb.third_moment
  error := by
    rw [tensor_output]
    exact tensor_error _ _ _ _ ha.target_gram hb.output_gram ha.error hb.error

theorem single_bounds (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (M U : Matrix ι ι ℂ)
    (a h w : ℝ) (v : ℕ) (ha : 1 / 2 ≤ a) (ha' : a ≤ 1) (hw : Wᴴ * W = 1)
    (he : Eᴴ * E = 1) (hblock : Eᴴ * W * E = (a : ℂ) • M) (hu : Uᴴ * U = 1)
    (herr : ‖M - U‖ ≤ h) (hv : (v : ℝ) ≤ w) :
    Bounds (single W E U a v) a h w v (‖M - U‖ * Real.sqrt (3 + ‖M - U‖)) := by
  obtain ⟨hp, hp'⟩ := forwardShare_bounds a ha ha'
  have hp0 : 0 ≤ forwardShare a := by linarith
  have hh := (norm_nonneg _).trans herr
  have hph : 0 ≤ inverseShare a + h := by rw [inverseShare_eq _ ha]; linarith
  have hph' := add_nonneg hp0 hh
  have h1 := tagged_gram E _ 1 he hp0 hp' (by decide)
  have h2 := tagged_gram E _ 2 he hp0 hp' (by decide)
  have hc := controlled_unitary W hw
  obtain ⟨herror, hf, hi, hl⟩ := clean_recovery W E M U a ‖M - U‖ ha ha' hw he hblock hu le_rfl
  refine ⟨h1, gram_comp _ _ h2 hu, hc, reflection_unitary _ h2, ?_, ?_,
    controlled_preserves_load W v, ?_, ?_, ?_, ?_⟩
  · simp only [single, Matrix.conjTranspose_neg, neg_mul_neg]
    exact reflection_unitary _ h1
  · intro i
    change labelLoad v i ≤ v
    unfold labelLoad
    split <;> omega
  · exact label_moment _ _ _ _ hph' hv h1 (hf.trans (identity_mono (add_le_add_right herr _)))
  · exact label_moment _ _ _ _ hph hv (beforeInverse_gram _ _ _ hc h1 h2)
      (hi.trans (identity_mono (add_le_add_right herr _)))
  · exact label_moment _ _ _ _ hph' hv (beforeLast_gram _ _ _ hc h1 h2)
      (hl.trans (identity_mono (add_le_add_right herr _)))
  · rw [← beforeLast_output] at herror
    exact herror

/-- The unitary run with three static reservations. -/
def capped (A : Batch ι κ) (a δ : ℝ) (S : ℕ) : Matrix κ κ ℂ :=
  let F := bypass A.call A.load (capacity (forwardShare a) δ S)
  let I := bypass A.callᴴ A.load (capacity (inverseShare a) δ S)
  F * A.beforeThird * I * A.afterFirst * F

theorem Bounds.capped_unitary {A : Batch ι κ} {a h w err : ℝ} {S : ℕ} (ha : Bounds A a h w S err)
    (δ : ℝ) (T : ℕ) : (A.capped a δ T)ᴴ * A.capped a δ T = 1 := by
  have hf := bypass_unitary _ _ (capacity (forwardShare a) δ T) ha.call_gram ha.preserves
  have hi := bypass_unitary _ _ (capacity (inverseShare a) δ T) ha.adjoint ha.preserves.adjoint
  exact gram_comp _ _ (gram_comp _ _ (gram_comp _ _ (gram_comp _ _ hf ha.third_gram) hi)
    ha.first_gram) hf

/-- Replacing a whole batch at each call incurs three amplitude errors. -/
theorem Bounds.capped_error {A : Batch ι κ} {a h w err : ℝ} {S : ℕ}
    (ha : Bounds A a h w S err) (δ : ℝ) (T : ℕ) (hT : S ≤ T)
    (hp : 0 ≤ forwardShare a + h) (hp' : 0 ≤ inverseShare a + h)
    (hd : h < δ) (hw : 0 < w) :
    ‖A.capped a δ T * A.input - A.target‖ ≤
      6 * Real.exp (-((δ - h) ^ 2 * T / w)) + err := by
  have hu i := (ha.load_bound i).trans hT
  have hf := bypass_unitary _ _ (capacity (forwardShare a) δ T) ha.call_gram ha.preserves
  have hi := bypass_unitary _ _ (capacity (inverseShare a) δ T) ha.adjoint ha.preserves.adjoint
  have h1 := bypass_error _ _ _ _ _ _ _ _ ha.call_gram hd hw hu
    (ha.first_moment.enlarge hp le_rfl hw.le hT)
  have h2 := bypass_error _ _ _ _ _ _ _ _ ha.adjoint hd hw hu
    (ha.second_moment.enlarge hp' le_rfl hw.le hT)
  have h3 := bypass_error _ _ _ _ _ _ _ _ ha.call_gram hd hw hu
    (ha.third_moment.enlarge hp le_rfl hw.le hT)
  have hs := replace_step _ _ _ _ hi (replace_same _ _ _ ha.first_gram h1) h2
  have hl := replace_step _ _ _ _ hf (replace_same _ _ _ ha.third_gram hs) h3
  refine (norm_sub_le_norm_sub_add_norm_sub _ A.output _).trans (add_le_add ?_ ha.error)
  simp only [capped, Matrix.mul_assoc]
  refine hl.trans ?_
  linarith

end Batch

end CoulombDynamics.Partition
