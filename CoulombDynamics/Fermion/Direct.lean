module

public import CoulombDynamics.Fermion.Coherence

/-!
# Uniform positive direct contribution

The joint phase bound is used term by term. Every omitted transfer has
nonnegative real contribution, so the selected cube suffices.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Parameters Momentum Record Lattice idx weight)
open CoulombDynamics.Frame (cube)

namespace CoulombDynamics.Fermion

variable {m g M W r : ℕ} {p : Parameters} {o u w v : Lattice} {s : Fin g} {t h : ℝ}

def direct (p : Parameters) (t : ℝ) (x y z : Record m g → ℂ) (v : Lattice) : ℝ :=
  weight p v * (transferElement p t v x z * transferElement p t (-v) y y).re

def exchangePart (p : Parameters) (t : ℝ) (x y z : Record m g → ℂ) (v : Lattice) : ℝ :=
  weight p v * (transferElement p t v y z * transferElement p t (-v) x y).re

theorem real_factor_re (a : ℝ) (b : ℂ) : ((a : ℂ) * b).re = a * b.re := by
  simp [Complex.mul_re]

theorem collision_parts (p : Parameters) (t : ℝ) (x y z : Record m g → ℂ) :
    (collision p t x y z).re =
      (∑ v ∈ cube (2*m), direct p t x y z v) -
      ∑ v ∈ cube (2*m), exchangePart p t x y z v := by
  simp only [collision, Complex.re_sum, real_factor_re, Complex.sub_re, mul_sub,
    Finset.sum_sub_distrib, Frame.sum_cube, direct, exchangePart]

theorem Inside.mono (ho : Inside M W o) (hm : M ≤ m) : Inside m W o := fun i =>
  ⟨(ho i).1, (ho i).2.trans (by exact_mod_cast hm)⟩

theorem direct_lower (ho : Inside M W o) (hu : Inside M W u) (hw : Inside M W w)
    (hm : M ≤ m) (ht : 0 ≤ t) (hth : t ≤ h) (hsmall : 384 * M * W * h / p.side ^ 2 ≤ 1)
    (s : Fin g) (v : Lattice) :
    weight p v * ((W : ℝ) ^ 3)⁻¹ ^ 2 *
      ((hits v (box m s o W) (box m s u W)).card *
        ((hits (-v) (box m s w W) (box m s w W)).card * (1 / 2 : ℝ))) ≤
      direct p t (packet (box m s o W)) (packet (box m s w W)) (packet (box m s u W)) v := by
  have h₁ := (ho.mono hm).card s
  have h₂ := (hu.mono hm).card s
  have h₃ := (hw.mono hm).card s
  rw [direct, transfer_packets _ _ _ (h₁.trans h₂.symm), transfer_packets _ _ _ rfl, h₁, h₃,
    mul_mul_mul_comm (((W ^ 3 : ℕ) : ℂ)⁻¹), ← sq, Nat.cast_pow, ← Complex.ofReal_natCast, ← Complex.ofReal_pow,
    ← Complex.ofReal_inv, ← Complex.ofReal_pow, real_factor_re, mul_assoc (weight p v)]
  apply mul_le_mul_of_nonneg_left _ (Frame.weight_nonneg _ _)
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum, Complex.re_sum]
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  refine Finset.sum_le_sum fun x hx => ?_
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum fun y hy => hitPhase_coherent ho hu hw ht hth hsmall hx hy

theorem goodShift_cube (hm : 4 * r ≤ m) (a : Grid r) : goodShift a ∈ cube (2*m) :=
  Finset.mem_image.mpr ⟨_, Finset.mem_univ _, goodShift_encode hm a⟩

theorem direct_sum_lower (ho : Inside M (4*r) o)
    (hu : Inside M (4*r) (adjacent o (4*r))) (hw : Inside M (4*r) w)
    (hm : M ≤ m) (hr : 0 < r) (ht : 0 ≤ t) (hth : t ≤ h)
    (hsmall : 384 * M * ((4*r : ℕ) : ℝ) * h / p.side ^ 2 ≤ 1) (s : Fin g) :
    ((4*r : ℕ) : ℝ) / p.side / 2097152 ≤
      ∑ v ∈ cube (2*m), direct p t (packet (box m s o (4*r))) (packet (box m s w (4*r)))
        (packet (box m s (adjacent o (4*r)) (4*r))) v := by
  have hp := p.side_pos
  have hW : 4 * r ≤ m := by have := ho 0; omega
  have hG : univ.image (@goodShift r) ⊆ cube (2*m) := by
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact goodShift_cube hW a
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hG (fun v _ _ =>
    le_trans (by have := Frame.weight_nonneg p v; positivity)
      (direct_lower ho hu hw hm ht hth hsmall s v)))
  rw [Finset.sum_image goodShift_injective.injOn]
  let W' := ((4 * r : ℕ) : ℝ)
  calc
    _ = ∑ _ : Grid r, (1 / (4 * p.side * W' ^ 2)) * (W' ^ 3)⁻¹ ^ 2 *
        ((r : ℝ) ^ 3 * ((r : ℝ) ^ 3 * (1 / 2))) := by
      rw [Finset.sum_const, Finset.card_univ, grid_card, nsmul_eq_mul]
      unfold W'
      push_cast
      field_simp
      ring
    _ ≤ _ := by
      refine Finset.sum_le_sum fun a _ => le_trans ?_
        (direct_lower ho hu hw hm ht hth hsmall s (goodShift a))
      have h₁ := adjacent_hits (ho.mono hm) (hu.mono hm) s a
      have h₂ := diagonal_hits (hw.mono hm) s a
      have hw' := goodShift_weight p a
      unfold W'
      have := Frame.weight_nonneg p (goodShift a)
      gcongr
      · exact_mod_cast h₁
      exact_mod_cast h₂

end CoulombDynamics.Fermion
