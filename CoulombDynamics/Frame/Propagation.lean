module

public import CoulombDynamics.Frame.Remainder

/-!
# Physical and normalized propagators

This file compares the full high-cutoff circuit with the laboratory
propagator, preserving its phase. It also gives the rescaled interaction
picture for the low-cutoff circuit and for the high-cutoff central factor.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Frame

open Matrix
open scoped Matrix.Norms.L2Operator


variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A B V R : Matrix ι ι ℂ}

theorem transport_exp (hR : R ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    transport R (NormedSpace.exp X) = NormedSpace.exp (transport R X) := by
  let u : (Matrix ι ι ℂ)ˣ := ⟨R, Rᴴ, hR.2, hR.1⟩
  exact (Matrix.exp_units_conj' u X).symm

theorem transport_evolve (hR : R ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) (t : ℝ) :
    transport R (evolve X t) = evolve (transport R X) t := by
  rw [evolve_eq, evolve_eq, transport_exp hR, transport_smul]

omit [DecidableEq ι] in
theorem transport_sub (R X Y : Matrix ι ι ℂ) :
    transport R (X - Y) = transport R X - transport R Y := by
  simp [transport, mul_sub, sub_mul]

theorem transport_cancel (hR : R ∈ unitaryGroup ι ℂ) (X : Matrix ι ι ℂ) :
    transport R (R * X * Rᴴ) = X := by
  have he : Rᴴ * R = 1 := hR.1
  rw [transport, ← mul_assoc, ← mul_assoc, he, one_mul, mul_assoc, he, mul_one]

theorem sandwich_bound (hA : Aᴴ = A) (hB : Bᴴ = B) (hR : R ∈ unitaryGroup ι ℂ)
    {t : ℝ} (ht : 0 ≤ t) :
    ‖evolve A t - R * evolve B t * Rᴴ‖ ≤ t * ‖transport R A - B‖ := by
  rw [← transport_norm hR, transport_sub, transport_evolve hR, transport_cancel hR]
  have ha : (transport R A)ᴴ = transport R A := by rw [transport_adjoint, hA]
  simpa using rounded_error ha hB ht t

omit [Fintype ι] in
theorem kinetic_hermitian (E : ι → ℝ) : (kinetic E)ᴴ = kinetic E := by
  simp [kinetic, diagonal_conjTranspose]

/-- The frame is constructed with the very same energy table that is used
to propagate the central kinetic phase. -/
theorem rotation_bound (E : ι → ℝ) (D : ℝ) (hV : Vᴴ = V) (p : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    ‖evolve (kinetic E + V) t -
       rotation E D V p 1 * evolve (kinetic E + central E D V p) t * (rotation E D V p 1)ᴴ‖ ≤
      t * ‖remainder E D V p‖ := by
  rw [remainder, rotated_one]
  exact sandwich_bound (by rw [conjTranspose_add, kinetic_hermitian, hV])
    (by rw [conjTranspose_add, kinetic_hermitian, central_hermitian E D V p hV])
    (rotation_unitary E D V p hV 1) ht

/-- Uniqueness for the global unitary initial-value problem. -/
theorem ordered_unique {F U : ℝ → Matrix ι ι ℂ} (hc : Continuous F)
    (hs : ∀ t, (F t)ᴴ = -F t) (hd : ∀ t, HasDerivAt U (F t * U t) t)
    (hu : U 0 = 1) : ordered F = U := by
  let f := fun s => (ordered F s)ᴴ * U s
  have hf (s : ℝ) : HasDerivAt f 0 s := by
    apply ((adjoint_ordered_deriv hc hs s).mul (hd s)).congr_deriv
    simp [mul_assoc]
  funext t
  have he := is_const_of_deriv_eq_zero (f := f)
    (fun s => (hf s).differentiableAt) (fun s => (hf s).deriv) t 0
  have hh : (ordered F t)ᴴ * U t = 1 := he.trans (by simp [f, hu])
  have hU : ordered F t * (ordered F t)ᴴ = 1 := (ordered_unitary hc hs t).2
  calc
    _ = ordered F t * ((ordered F t)ᴴ * U t) := by rw [hh, mul_one]
    _ = _ := by rw [← mul_assoc, hU, one_mul]

/-- Rescaled anti-Hermitian interaction-picture generator. -/
def normalized (A V : Matrix ι ι ℂ) (d t : ℝ) : Matrix ι ι ℂ :=
  d⁻¹ • ((-Complex.I) • transport (evolve A (d⁻¹ * t)) V)

theorem normalized_continuous (A V : Matrix ι ι ℂ) (d : ℝ) : Continuous (normalized A V d) := by
  unfold normalized transport evolve
  have hc := flow_continuous ((-Complex.I) • A)
  fun_prop

theorem normalized_skew (A : Matrix ι ι ℂ) (hV : Vᴴ = V) (d t : ℝ) :
    (normalized A V d t)ᴴ = -normalized A V d t := by
  rw [normalized, conjTranspose_smul, star_trivial,
    skew_generator (by rw [transport_adjoint, hV]), smul_neg]

theorem normalized_norm (hA : Aᴴ = A) (V : Matrix ι ι ℂ) {d : ℝ} (hd : 0 ≤ d) (t : ℝ) :
    ‖normalized A V d t‖ = d⁻¹ * ‖V‖ := by
  rw [normalized, norm_smul, norm_smul, transport_norm (evolve_unitary hA _)]
  simp [Real.norm_eq_abs, abs_of_nonneg hd]

def moving (A V : Matrix ι ι ℂ) (t : ℝ) :=
  (evolve A t)ᴴ * evolve (A + V) t

@[simp] theorem moving_zero (A V : Matrix ι ι ℂ) : moving A V 0 = 1 := by
  simp [moving, evolve]

theorem moving_deriv (hA : Aᴴ = A) (V : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (moving A V) (((-Complex.I) • transport (evolve A t) V) * moving A V t) t := by
  have hd := adjoint_deriv (flow_deriv' ((-Complex.I) • A) t)
  rw [conjTranspose_mul, skew_generator hA, mul_neg] at hd
  have hcancel : evolve A t * (evolve A t)ᴴ = 1 := (evolve_unitary hA t).2
  apply (hd.mul (flow_deriv' ((-Complex.I) • (A + V)) t)).congr_deriv
  rw [transport, moving, smul_mul_assoc _ (_ * V * evolve A t), mul_assoc _ (evolve A t), ← mul_assoc (evolve A t),
    hcancel, one_mul]
  simp only [evolve, add_mul, mul_add, neg_mul, smul_mul_assoc, mul_smul_comm, mul_assoc, smul_add]
  abel

theorem normalized_ordered (hA : Aᴴ = A) (hV : Vᴴ = V) (d : ℝ) :
    ordered (normalized A V d) = fun t => moving A V (d⁻¹ * t) := by
  apply ordered_unique (normalized_continuous _ _ _) (normalized_skew A hV _)
  · intro t
    have hd : HasDerivAt (fun s : ℝ => d⁻¹ * s) d⁻¹ t := by
      simpa using (hasDerivAt_id' t).const_mul d⁻¹
    rw [normalized, smul_mul_assoc]
    exact (moving_deriv hA V (d⁻¹ * t)).scomp t hd
  · simp

/-- After the normalized interaction, a single final free evolution restores
the laboratory picture. -/
theorem normalized_evolution (hA : Aᴴ = A) (hV : Vᴴ = V) {d : ℝ} (hd : 0 < d) (T : ℝ) :
    evolve A T * ordered (normalized A V d) (d * T) = evolve (A + V) T := by
  simp only [normalized_ordered hA hV]
  rw [inv_mul_cancel_left₀ hd.ne', moving, ← mul_assoc,
    show evolve A T * (evolve A T)ᴴ = 1 from (evolve_unitary hA T).2, one_mul]

end CoulombDynamics.Frame
