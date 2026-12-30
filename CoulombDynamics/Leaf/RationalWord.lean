module

public import CoulombDynamics.Uniform.Fraction
public import CoulombDynamics.Uniform.Physical

/-!
# Exact integer instructions for physical scalars

Each value has an explicit numerator and denominator. The maximum used
for the kinetic clamp is decided by a signed integer comparison.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame CoulombDynamics.Uniform

structure RationalWord (b : ℕ) (x : ℝ) where
  word : Uniform.Fraction
  size : word.Fits b
  sound : word.value = x

namespace RationalWord
variable {a b : ℕ} {x y : ℝ} {p : Parameters} {T : ℝ}

def load (u : Uniform.Fraction) (h : u.Fits b) : RationalWord b u.value := ⟨u,h,rfl⟩

def mono (u : RationalWord a x) (h : a ≤ b) : RationalWord b x :=
  ⟨u.word,u.size.mono h,u.sound⟩

def congr (u : RationalWord a x) (h : x = y) : RationalWord a y :=
  ⟨u.word,u.size,u.sound.trans h⟩

def nat (n : ℕ) (h : n ≤ 2^a) : RationalWord a (n:ℝ) :=
  ⟨.literal n,Uniform.Fraction.fits_literal _ (by simpa using h),by simp⟩

def mul (u : RationalWord a x) (v : RationalWord b y) : RationalWord (a+b) (x*y) :=
  ⟨u.word.times v.word,u.size.times v.size,by simp [u.sound,v.sound]⟩

def inv (u : RationalWord a x) : RationalWord a x⁻¹ :=
  ⟨u.word.reciprocal,u.size.reciprocal,by simp [u.sound]⟩

def max (u : RationalWord a x) (v : RationalWord a y) : RationalWord a (Max.max x y) := by
  have he : u.word.num * v.word.den ≤ v.word.num * u.word.den ↔ x ≤ y := by
    conv_rhs => rw [← u.sound,← v.sound]
    rw [Uniform.Fraction.value,Uniform.Fraction.value,div_le_div_iff₀
      (by exact_mod_cast u.size.1) (by exact_mod_cast v.size.1)]
    norm_cast
  if h : u.word.num * v.word.den ≤ v.word.num * u.word.den then
    exact v.congr (max_eq_right (he.mp h)).symm
  else
    exact u.congr (max_eq_left (le_of_not_ge (mt he.mpr h))).symm

def down (s : DyadicSample b x) (hx : 0 ≤ x) (hu : x ≤ (2:ℝ)^a) :
    RationalWord (a+b) s.down := by
  refine ⟨⟨Max.max 0 (s.code-1),2^b⟩,⟨by dsimp; positivity,?_,?_⟩,?_⟩
  · apply grid_magnitude (w:=a) (b:=b)
    rw [← s.down_code,abs_of_nonneg s.nonneg]
    exact (s.le hx).trans hu
  · exact Nat.pow_le_pow_right (by decide) (Nat.le_add_left _ _)
  · simp [Uniform.Fraction.value,s.down_code,gridValue]

def beta (r : ScalarSample p T b) : RationalWord b r.beta :=
  (down (a:=0) r.inverse (inv_nonneg.mpr p.side_pos.le)
    (by simpa using inverse_side_le p)).mono (by omega)

def kappa (r : ScalarSample p T b) : RationalWord (5+2*b) r.kappa := by
  let c : RationalWord 2 4 := (nat 4 (by decide : 4 ≤ 2^2)).congr (by norm_num)
  let x := (beta r).mul (beta r)
  let y := down (a:=5) r.prefactor (prefactor_nonnegative _)
    ((prefactor_le p).trans (by norm_num))
  exact ((c.mul (x.congr (sq r.beta).symm)).mono (by omega)).max (y.mono (by omega))

def cutoff (r : ScalarSample p T b) (h : 0 < r.beta) {m : ℕ} (hm : m ≤ 2^a) :
    RationalWord (a+b) ((r.box h).cutoff m) :=
  ((nat m hm).mul (beta r)).congr (by rw [Parameters.cutoff,div_eq_mul_inv,r.box_inverse])

end RationalWord
end CoulombDynamics.Leaf
