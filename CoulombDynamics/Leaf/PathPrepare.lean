module

public import CoulombDynamics.Leaf.PathAmplitude

/-!
# Bidirectional isometries and their exact overlap

A uniform address is loaded before applying either isometry. Taking
the adjoint of the reverse preparation cancels the address space with
one factor of its cardinality in the denominator.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Channel

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

variable {ι α β γ : Type*}

def stack (U : Matrix β ι ℂ) (V : Matrix γ ι ℂ) : Matrix (β ⊕ γ) ι ℂ :=
  Matrix.of fun i j => Sum.elim (fun b => U b j) (fun c => V c j) i

theorem stack_gram [Fintype β] [Fintype γ] (U X : Matrix β ι ℂ) (V Y : Matrix γ ι ℂ) :
    (stack U V)ᴴ * stack X Y = Uᴴ * X + Vᴴ * Y := by
  ext i j
  simp only [Matrix.mul_apply,Fintype.sum_sum_type,Matrix.add_apply]
  rfl

abbrev Labels (ι α : Type*) := (ι × α) ⊕ (ι × α) ⊕ (ι × α)

variable [DecidableEq ι] [DecidableEq α] (K : Channel ι α)

def forwards : Matrix (Labels ι α) (ι × α) ℂ :=
  stack K.outbound.core (stack K.outbound.failure 0)

def backwards : Matrix (Labels ι α) (ι × α) ℂ :=
  stack K.inbound.core (stack 0 K.inbound.failure)

variable [Fintype ι] [Fintype α]

theorem forwards_gram : K.forwardsᴴ * K.forwards = 1 := by
  rw [forwards,stack_gram,stack_gram,Matrix.mul_zero,add_zero,K.outbound.with_failure]

theorem backwards_gram : K.backwardsᴴ * K.backwards = 1 := by
  rw [backwards,stack_gram,stack_gram,Matrix.mul_zero,zero_add,K.inbound.with_failure]

theorem path_overlap : K.backwardsᴴ * K.forwards = K.core := by
  rw [backwards,forwards,stack_gram,stack_gram,conjTranspose_zero,Matrix.zero_mul,Matrix.mul_zero,
    add_zero,add_zero,K.matching_core]

def flat (ι α : Type*) [DecidableEq ι] [Fintype α] : Matrix (ι × α) ι ℂ :=
  Matrix.of fun x i => if x.1 = i then (Real.sqrt (Fintype.card α : ℝ) : ℂ)⁻¹ else 0

omit [DecidableEq α] in
theorem mul_flat (M : Matrix β (ι × α) ℂ) (x : β) (i : ι) :
    (M * flat ι α) x i = (∑ a, M x (i,a)) * (Real.sqrt (Fintype.card α : ℝ) : ℂ)⁻¹ := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,flat,of_apply,Finset.sum_mul]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

omit [DecidableEq α] in
theorem flat_mul (M : Matrix (ι × α) β ℂ) (i : ι) (x : β) :
    ((flat ι α)ᴴ * M) i x = (Real.sqrt (Fintype.card α : ℝ) : ℂ)⁻¹ * ∑ a, M (i,a) x := by
  simp only [Matrix.mul_apply,Fintype.sum_prod_type,flat,of_apply,conjTranspose_apply,Finset.mul_sum]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hji
    simp [hji]
  · simp

omit [DecidableEq α] in
theorem flat_average (M : Matrix (ι × α) (ι × α) ℂ) (i j : ι) :
    ((flat ι α)ᴴ * M * flat ι α) i j =
      (Fintype.card α : ℝ)⁻¹ • ∑ a, ∑ b, M (i,b) (j,a) := by
  rw [mul_flat]
  simp_rw [flat_mul]
  rw [← Finset.mul_sum,mul_comm _ ((Real.sqrt (Fintype.card α : ℝ) : ℂ)⁻¹),
    ← mul_assoc,← pow_two,inv_pow,← Complex.ofReal_pow,Real.sq_sqrt (Nat.cast_nonneg _)]
  simp [Complex.real_smul]

theorem flat_core : (flat ι α)ᴴ * K.core * flat ι α = K.matrix := by
  ext i j
  rw [flat_average,K.sum_core,matrix,Matrix.smul_apply]

variable [Nonempty α]

theorem flat_gram : (flat ι α)ᴴ * flat ι α = 1 := by
  ext i j
  have h := flat_average (1 : Matrix (ι × α) (ι × α) ℂ) i j
  rw [Matrix.mul_one] at h
  rw [h,Matrix.one_apply]
  by_cases he : i = j
  · subst j
    simp [Matrix.one_apply,Complex.real_smul,Fintype.card_ne_zero]
  · simp [he]

def prepareForward : Matrix (Labels ι α) ι ℂ := K.forwards * flat ι α

def prepareReverse : Matrix (Labels ι α) ι ℂ := K.backwards * flat ι α

theorem prepare_forward : K.prepareForwardᴴ * K.prepareForward = 1 := by
  rw [prepareForward,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc K.forwardsᴴ,
    K.forwards_gram,Matrix.one_mul,flat_gram]

theorem prepare_reverse : K.prepareReverseᴴ * K.prepareReverse = 1 := by
  rw [prepareReverse,conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc K.backwardsᴴ,
    K.backwards_gram,Matrix.one_mul,flat_gram]

omit [Nonempty α] in
theorem matching_preparations : K.prepareReverseᴴ * K.prepareForward = K.matrix := by
  rw [prepareReverse,prepareForward,conjTranspose_mul,Matrix.mul_assoc,
    ← Matrix.mul_assoc K.backwardsᴴ,K.path_overlap,← Matrix.mul_assoc,K.flat_core]

end CoulombDynamics.Leaf.Channel
