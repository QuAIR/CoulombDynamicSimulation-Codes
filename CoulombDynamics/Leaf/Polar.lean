module

public import CoulombDynamics.Leaf.Tickets
public import CoulombDynamics.Uniform.Pi
public import CoulombDynamics.Workspace.Reflection

/-!
# Polar path values with signed magnitude

Every source contributes a rational multiple of pi. Free phases add a
rational angle in radians. Full turns are removed before approximating
pi, so the phase error is independent of the momentum cutoff.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model CoulombDynamics.Workspace
open CoulombDynamics.Uniform

structure Polar where
  scale : ℝ
  radians : ℝ
  turns : ℝ

namespace Polar

def value (a : Polar) := (a.scale : ℂ) * cis (a.radians + a.turns * Real.pi)

def combine (a b : Polar) : Polar :=
  ⟨a.scale*b.scale,a.radians+b.radians,a.turns+b.turns⟩

def scalar (s : ℝ) : Polar := ⟨s,0,0⟩

def phase (x y : ℝ) : Polar := ⟨1,x,y⟩

@[simp] theorem value_scalar (s : ℝ) : (scalar s).value = s := by simp [value,scalar]
@[simp] theorem value_phase (x y : ℝ) :
    (phase x y).value = cis (x+y*Real.pi) := by simp [value,phase]

@[simp] theorem norm_value (a : Polar) : ‖a.value‖ = |a.scale| := by
  rw [value,norm_mul,norm_cis,mul_one,Complex.norm_real,Real.norm_eq_abs]

@[simp] theorem value_combine (a b : Polar) : (a.combine b).value = a.value * b.value := by
  simp only [value,combine,Complex.ofReal_mul]
  rw [show a.radians+b.radians+(a.turns+b.turns)*Real.pi =
    (a.radians+a.turns*Real.pi)+(b.radians+b.turns*Real.pi) by ring, cis_add]
  ring

theorem period (z : ℤ) : cis (z*(2*Real.pi)) = 1 := by
  rw [cis,Complex.ofReal_mul,Complex.ofReal_intCast,Complex.ofReal_mul,Complex.ofReal_ofNat,
    mul_assoc]
  exact (Complex.exp_periodic.int_mul z).eq.trans Complex.exp_zero

def positiveTurns (a : Polar) := a.turns + if a.scale < 0 then 1 else 0
def reduced (a : Polar) := 2*Int.fract (a.positiveTurns/2)
def angle (a : Polar) := a.radians + a.reduced*Real.pi

theorem polar_form (a : Polar) :
    (↑|a.scale| : ℂ) * cis a.angle = a.value := by
  have hc : cis a.angle = cis (a.radians + a.positiveTurns*Real.pi) := by
    have hh := period (-⌊a.positiveTurns/2⌋)
    rw [angle,reduced,Int.fract, show a.radians +
        2*(a.positiveTurns/2-↑⌊a.positiveTurns/2⌋)*Real.pi =
        (a.radians+a.positiveTurns*Real.pi) + ↑(-⌊a.positiveTurns/2⌋)*(2*Real.pi) by
          rw [Int.cast_neg]; ring, cis_add, hh, mul_one]
  rw [hc, positiveTurns,value]
  by_cases h : a.scale < 0
  · rw [ite_eq_left h, abs_of_neg h, Complex.ofReal_neg,
      show a.radians+(a.turns+1)*Real.pi = (a.radians+a.turns*Real.pi)+Real.pi by ring,
      cis_add,Reflection.cis_pi]
    ring
  · rw [ite_eq_right h, add_zero, abs_of_nonneg (not_lt.mp h)]

def approximation (a : Polar) (s : ℕ) :=
  a.radians + a.reduced * gridValue s (piSample s).code

def phaseCode (a : Polar) (s : ℕ) := floorCode s (a.approximation s)
def dyadicAngle (a : Polar) (s : ℕ) := gridValue s (a.phaseCode s)

theorem angle_error (a : Polar) (s : ℕ) :
    |a.dyadicAngle s - a.angle| ≤ 3 * unitError s := by
  have hr : |a.reduced| ≤ 2 := by
    rw [reduced,abs_of_nonneg (mul_nonneg (by norm_num) (Int.fract_nonneg _))]
    exact mul_le_of_le_one_right (by norm_num) (Int.fract_lt_one _).le
  have hp : |a.approximation s - a.angle| ≤ 2 * unitError s := by
    rw [approximation,angle,add_sub_add_left_eq_sub, ← mul_sub, abs_mul,
      abs_sub_comm (gridValue _ _)]
    exact mul_le_mul hr (piSample s).close (abs_nonneg _) (by norm_num)
  have hf := floorCode_error s (a.approximation s)
  apply (abs_sub_le _ (a.approximation s) _).trans
  rw [abs_sub_comm,dyadicAngle,phaseCode,abs_of_nonneg hf.1]
  unfold unitError at hp ⊢
  linarith [hf.2]

def count (a : Polar) (s : ℕ) := Grid.cut (2^s) |a.scale|
def rounded (a : Polar) (s : ℕ) : ℂ :=
  ((a.count s : ℝ)/(2^s : ℕ)) • cis (a.dyadicAngle s)

theorem rounded_error (a : Polar) (s : ℕ) (ha : ‖a.value‖ ≤ 1) :
    ‖a.rounded s - a.value‖ ≤ 4*unitError s := by
  rw [norm_value] at ha
  rw [rounded, Complex.real_smul, ← a.polar_form, count]
  apply (cut_phase_error (by positivity) (abs_nonneg _) ha (a.angle_error s)).trans
  rw [Nat.cast_pow,Nat.cast_ofNat]
  unfold unitError
  exact le_of_eq (by ring)

end Polar
end CoulombDynamics.Leaf
