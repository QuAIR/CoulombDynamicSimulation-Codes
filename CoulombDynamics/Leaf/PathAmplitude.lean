module

public import CoulombDynamics.Leaf.Scaled

/-!
# Common success labels for the two directions of a path

Both preparations use the oriented input and its address as the success
label. They carry the same absolute amplitude. The reverse preparation
also contains the conjugate phase. Separate failure spaces keep all
rejected branches out of the overlap.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf.Channel

open Matrix
open scoped Matrix.Norms.L2Operator ComplexConjugate

def splitAmplitude (z : ℂ) : ℂ := Real.sqrt ‖z‖

def reverseWeight (z : ℂ) : ℂ := conj (z / splitAmplitude z)

@[simp] theorem split_norm (z : ℂ) : ‖splitAmplitude z‖ = Real.sqrt ‖z‖ := by
  simp [splitAmplitude,Complex.norm_real]

@[simp] theorem reverse_norm (z : ℂ) : ‖reverseWeight z‖ = Real.sqrt ‖z‖ := by
  rw [reverseWeight,Complex.norm_conj,norm_div,split_norm]
  by_cases h : z = 0
  · simp [h]
  · exact (div_eq_iff (by positivity)).mpr (by rw [← pow_two,Real.sq_sqrt (norm_nonneg _)])

theorem reverse_split (z : ℂ) : conj (reverseWeight z) * splitAmplitude z = z := by
  by_cases h : z = 0
  · simp [h,reverseWeight]
  · have hs : splitAmplitude z ≠ 0 := norm_ne_zero_iff.mp (by rw [split_norm]; positivity)
    rw [reverseWeight,starRingEnd_self_apply,div_mul_cancel₀ _ hs]

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α] (K : Channel ι α)

omit [DecidableEq ι] [DecidableEq α] in
def outbound : Channel ι α where
  forward := id
  backward := id
  amp x := splitAmplitude (K.amp x)
  inverse _ _ := rfl
  bound x := (split_norm _).trans_le (Real.sqrt_le_one.mpr (K.bound x))

def inbound : Channel ι α where
  forward := K.backward
  backward := K.forward
  amp y := if K.forward (K.backward y) = y then reverseWeight (K.amp (K.backward y)) else 0
  inverse y hy := by
    by_contra h
    exact hy (ite_eq_right h)
  bound y := by
    split
    · exact (reverse_norm _).trans_le (Real.sqrt_le_one.mpr (K.bound _))
    · simp

theorem inbound_hit (x : ι × α) (h : K.amp x ≠ 0) :
    K.inbound.amp (K.forward x) = reverseWeight (K.amp x) := by
  simp only [inbound,K.inverse x h,ite_true]

theorem reverse_entry (x y : ι × α) :
    conj (K.inbound.core x y) * splitAmplitude (K.amp x) = K.core y x := by
  rw [core_apply,core_apply]
  by_cases h : K.amp x = 0
  · simp [h,splitAmplitude]
  by_cases he : K.forward x = y
  · subst y
    rw [ite_eq_left (show K.inbound.forward (K.forward x) = x from K.inverse x h),
      K.inbound_hit x h,reverse_split,ite_eq_left rfl]
  · rw [ite_eq_right he]
    by_cases hb : K.inbound.forward y = x
    · have hz : K.inbound.amp y = 0 := by
        by_contra hn
        exact he (hb ▸ K.inbound.inverse y hn : K.forward x = y)
      simp [hz]
    · simp [hb]

variable [Fintype ι] [Fintype α]

theorem matching_core : K.inbound.coreᴴ * K.outbound.core = K.core := by
  ext y x
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [conjTranspose_apply,K.outbound.core_apply,ite_eq_left (show K.outbound.forward x = x from rfl)]
    exact K.reverse_entry x y
  · intro z _ hne
    rw [core_apply,ite_eq_right (show K.outbound.forward x ≠ z from Ne.symm hne),mul_zero]
  · simp

theorem core_gram : K.coreᴴ * K.core = diagonal (fun x => ((‖K.amp x‖:ℂ)^2)) := by
  ext x y
  rw [Matrix.mul_apply,diagonal_apply]
  by_cases h : x = y
  · subst y
    rw [ite_eq_left rfl,Finset.sum_eq_single (K.forward x)]
    · simp [Complex.conj_mul']
    · intro z _ hn
      simp [hn.symm]
    · simp
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun z _ => ?_
    rw [conjTranspose_apply,core_apply,core_apply]
    by_cases hx : K.amp x = 0
    · simp [hx]
    by_cases hy : K.amp y = 0
    · simp [hy]
    split
    next he =>
      rw [ite_eq_right (fun he' => h (K.injective_on hx hy (he.trans he'.symm))),mul_zero]
    · simp

omit [Fintype ι] [Fintype α] in
def failure : Matrix (ι × α) (ι × α) ℂ :=
  diagonal (fun x => (Real.sqrt (1 - ‖K.amp x‖^2) : ℂ))

theorem with_failure : K.coreᴴ * K.core + K.failureᴴ * K.failure = 1 := by
  rw [core_gram,failure,diagonal_conjTranspose,diagonal_mul_diagonal,diagonal_add,
    ← diagonal_one]
  congr 1
  funext x
  have h : 0 ≤ 1 - ‖K.amp x‖^2 :=
    sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (K.bound _))
  simp only [Pi.star_apply,Complex.star_def,Complex.conj_ofReal,← pow_two,
    ← Complex.ofReal_pow,Real.sq_sqrt h]
  simp

end CoulombDynamics.Leaf.Channel
