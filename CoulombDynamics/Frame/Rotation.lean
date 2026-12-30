module

public import CoulombDynamics.Frame.Gap
public import CoulombDynamics.Frame.Ordered
public import CoulombDynamics.Frame.Duhamel

/-!
# The exact coupling rotation

The kinetic table in both gap multipliers is also the table used in the
derivative formula. All identities are exact, independent of the location
of rounded energies relative to the window boundary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Conjugate an observable by a change of basis. -/
def transport (R X : Matrix ι ι ℂ) := Rᴴ * X * R

omit [DecidableEq ι] in
theorem transport_add (R X Y : Matrix ι ι ℂ) :
    transport R (X + Y) = transport R X + transport R Y := by
  simp [transport, mul_add, add_mul]

omit [DecidableEq ι] in
theorem transport_smul {𝕜 : Type*} [Monoid 𝕜] [DistribMulAction 𝕜 ℂ] [IsScalarTower 𝕜 ℂ ℂ]
    [SMulCommClass 𝕜 ℂ ℂ] (R X : Matrix ι ι ℂ) (a : 𝕜) :
    transport R (a • X) = a • transport R X := by
  simp [transport, mul_smul_comm, smul_mul_assoc]

omit [DecidableEq ι] in
theorem transport_sum {α : Type*} (R : Matrix ι ι ℂ) (s : Finset α) (X : α → Matrix ι ι ℂ) :
    transport R (∑ i ∈ s, X i) = ∑ i ∈ s, transport R (X i) := by
  simp only [transport, Finset.mul_sum, Finset.sum_mul]

omit [DecidableEq ι] in
theorem transport_adjoint (R X : Matrix ι ι ℂ) :
    (transport R X)ᴴ = transport R Xᴴ := by
  simp [transport, mul_assoc]

@[simp] theorem transport_one (X : Matrix ι ι ℂ) : transport 1 X = X := by simp [transport]

theorem transport_norm {R : Matrix ι ι ℂ} (hR : R ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    ‖transport R X‖ = ‖X‖ := by
  have hh : Rᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff]
    change Rᴴ * (Rᴴ)ᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact hR.1
  rw [transport, CStarRing.norm_mul_mem_unitary _ hR, CStarRing.norm_mem_unitary_mul _ hh]

theorem transport_deriv {R B : ℝ → Matrix ι ι ℂ} {z : ℝ} {X K : Matrix ι ι ℂ}
    (hr : HasDerivAt R (-(K * R z)) z) (hs : Kᴴ = -K) (hb : HasDerivAt B X z) :
    HasDerivAt (fun y => transport (R y) (B y))
      (transport (R z) (X + bracket K (B z))) z := by
  have hd := adjoint_deriv hr
  rw [conjTranspose_neg, conjTranspose_mul, hs, mul_neg, neg_neg] at hd
  apply ((hd.mul hb).mul hr).congr_deriv
  simp only [Pi.mul_apply, transport, bracket, mul_neg, mul_add, add_mul, sub_mul, mul_sub, mul_assoc]
  abel

theorem transport_const_deriv {R : ℝ → Matrix ι ι ℂ} {z : ℝ} {K : Matrix ι ι ℂ}
    (hr : HasDerivAt R (-(K * R z)) z) (hs : Kᴴ = -K) (X : Matrix ι ι ℂ) :
    HasDerivAt (fun y => transport (R y) X) (transport (R z) (bracket K X)) z := by
  simpa only [zero_add] using transport_deriv hr hs (hasDerivAt_const z X)

variable (E : ι → ℝ) (D : ℝ) (V : Matrix ι ι ℂ) (p : ℕ)

omit [DecidableEq ι] in
theorem generator_continuous : Continuous (generator E D V p) := by
  unfold generator
  fun_prop

omit [DecidableEq ι] in
theorem retained_continuous : Continuous (retained E D V p) := by
  unfold retained
  fun_prop

/-- The coupling rotation uses the negative of the skew-adjoint generator. -/
def rotation := ordered (fun z => -generator E D V p z)

@[simp] theorem rotation_zero : rotation E D V p 0 = 1 := ordered_zero _

theorem rotation_continuous : Continuous (rotation E D V p) :=
  ordered_continuous (generator_continuous E D V p).neg

theorem rotation_deriv (z : ℝ) :
    HasDerivAt (rotation E D V p) (-(generator E D V p z * rotation E D V p z)) z := by
  simpa only [rotation, Pi.neg_apply, neg_mul] using! ordered_deriv (generator_continuous E D V p).neg z

theorem rotation_unitary (hV : Vᴴ = V) (z : ℝ) : rotation E D V p z ∈ unitaryGroup ι ℂ := by
  apply ordered_unitary (generator_continuous E D V p).neg
  intro s
  rw [Pi.neg_apply, conjTranspose_neg, generator_adjoint E D V hV]

/-- The conjugated Hamiltonian, before evaluating the coupling at one. -/
def rotated (z : ℝ) :=
  transport (rotation E D V p z) (kinetic E + (z : ℂ) • V)

@[simp] theorem rotated_zero : rotated E D V p 0 = kinetic E := by
  simp [rotated]

@[simp] theorem rotated_one :
    rotated E D V p 1 = transport (rotation E D V p 1) (kinetic E + V) := by
  simp [rotated]

/-- Equation tel. The last chain is unfiltered. -/
theorem rotated_deriv (hV : Vᴴ = V) (z : ℝ) :
    HasDerivAt (rotated E D V p)
      (transport (rotation E D V p z)
        (retained E D V p z + ((z : ℂ)^p) • chain E D V p)) z := by
  rw [← telescope]
  apply transport_deriv (rotation_deriv E D V p z) (generator_adjoint E D V hV p z)
  have hd := ((hasDerivAt_id' z).ofReal_comp.smul_const V).const_add (kinetic E)
  simpa using hd

/-- The corresponding exact integral, including the high-degree remainder. -/
theorem rotated_integral (hV : Vᴴ = V) (z : ℝ) :
    rotated E D V p z - kinetic E =
      ∫ y in (0 : ℝ)..z, transport (rotation E D V p y)
        (retained E D V p y + ((y : ℂ)^p) • chain E D V p) := by
  have hc : Continuous (fun y => transport (rotation E D V p y)
        (retained E D V p y + ((y : ℂ)^p) • chain E D V p)) := by
    have hr := rotation_continuous E D V p
    have hy := retained_continuous E D V p
    unfold transport
    fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ => rotated_deriv E D V p hV y) (hc.intervalIntegrable _ _), rotated_zero]

end CoulombDynamics.Frame
