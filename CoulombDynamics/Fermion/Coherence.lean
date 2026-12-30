module

public import CoulombDynamics.Fermion.Overlaps

/-!
# Coherence on the entire direct overlap

The second overlap constrains the shared transfer to one packet width.
The energy difference in either packet is therefore controlled by the
width times the largest index in the packing.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Parameters Record Lattice idx orbitalEnergy orbitalPhase)

namespace CoulombDynamics.Fermion

variable {m g M W : ℕ} {p : Parameters} {o u w v : Lattice} {s : Fin g} {t h : ℝ}

theorem Inside.coord (ho : Inside M W o) {a : Record m g} (ha : a ∈ box m s o W) (i : Fin 3) :
    0 ≤ (idx a.1 i : ℝ) ∧ (idx a.1 i : ℝ) ≤ M := by
  have := ho i
  have := (mem_box.mp ha).2 i
  exact_mod_cast (show 0 ≤ idx a.1 i ∧ idx a.1 i ≤ M by omega)

theorem diagonal_transfer_bound {a b : Record m g}
    (ha : (a,b) ∈ hits (-v) (box m s w W) (box m s w W)) (i : Fin 3) :
    |(v i : ℝ)| ≤ W := by
  obtain ⟨⟨ha,hb⟩,_,he⟩ := mem_hits.mp ha
  have h₁ := (mem_box.mp ha).2 i
  have h₂ := (mem_box.mp hb).2 i
  rw [he, Pi.add_apply, Pi.neg_apply] at h₁
  rw [abs_le]
  exact_mod_cast (show -(W : ℤ) ≤ v i ∧ v i ≤ (W : ℤ) by omega)

theorem hit_sq_bound (ho : Inside M W o) (hu : Inside M W u)
    {a b : Record m g} (ha : (a,b) ∈ hits v (box m s o W) (box m s u W))
    (hv : ∀ i, |(v i : ℝ)| ≤ W) :
    |Model.sq (idx a.1) - Model.sq (idx b.1)| ≤ 6 * (M : ℝ) * W := by
  obtain ⟨⟨ha,hb⟩,_,he⟩ := mem_hits.mp ha
  rw [Model.sq, Model.sq, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 3, (2 * (M : ℝ)) * W := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h₁ := ho.coord ha i
      have h₂ := hu.coord hb i
      have he' : (idx a.1 i : ℝ) - idx b.1 i = v i := by
        rw [he, Pi.add_apply, Int.cast_add, add_sub_cancel_left]
      rw [sq_sub_sq, abs_mul, he', abs_of_nonneg (add_nonneg h₁.1 h₂.1)]
      exact mul_le_mul (by linarith) (hv i) (abs_nonneg _) (by positivity)
    _ = _ := by simp; ring

theorem hit_energy_bound (p : Parameters) (ho : Inside M W o) (hu : Inside M W u)
    {a b : Record m g} (ha : (a,b) ∈ hits v (box m s o W) (box m s u W))
    (hv : ∀ i, |(v i : ℝ)| ≤ W) :
    |orbitalEnergy p a - orbitalEnergy p b| ≤ 192 * M * W / p.side ^ 2 := by
  have := p.side_pos
  simp only [orbitalEnergy, ← mul_sub, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi ^ 2 / p.side ^ 2)]
  calc
    _ ≤ (2 * (4 : ℝ) ^ 2 / p.side ^ 2) * (6 * M * W) := by
      apply mul_le_mul _ (hit_sq_bound ho hu ha hv) (abs_nonneg _) (by positivity)
      gcongr
      exact Real.pi_lt_four.le
    _ = _ := by ring

theorem hitPhase_mul (p : Parameters) (t : ℝ) (a b c d : Record m g) :
    hitPhase p t (a,b) * hitPhase p t (c,d) =
      Complex.exp (((t * ((orbitalEnergy p a - orbitalEnergy p b) +
        (orbitalEnergy p c - orbitalEnergy p d)) : ℝ) : ℂ) * Complex.I) := by
  simp only [hitPhase, orbitalPhase, ← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem hitPhase_coherent (ho : Inside M W o) (hu : Inside M W u)
    (hw : Inside M W w)
    (ht : 0 ≤ t) (hth : t ≤ h) (hsmall : 384 * M * W * h / p.side ^ 2 ≤ 1)
    {x y : Record m g × Record m g}
    (hx : x ∈ hits v (box m s o W) (box m s u W))
    (hy : y ∈ hits (-v) (box m s w W) (box m s w W)) :
    1 / 2 ≤ (hitPhase p t x * hitPhase p t y).re := by
  obtain ⟨a,b⟩ := x
  obtain ⟨c,d⟩ := y
  have hv := diagonal_transfer_bound hy
  have hn : ∀ i, |(((-v) i : ℤ) : ℝ)| ≤ W := fun i => by simpa using hv i
  have h₁ := hit_energy_bound p ho hu hx hv
  have h₂ := hit_energy_bound p hw hw hy hn
  let θ := t * ((orbitalEnergy p a - orbitalEnergy p b) +
    (orbitalEnergy p c - orbitalEnergy p d))
  have hθ : |θ| ≤ 1 := by
    unfold θ
    rw [abs_mul, abs_of_nonneg ht]
    exact (mul_le_mul hth ((abs_add_le _ _).trans (add_le_add h₁ h₂))
      (abs_nonneg _) (ht.trans hth)).trans (le_trans (by ring_nf; exact le_rfl) hsmall)
  rw [hitPhase_mul, Complex.exp_re]
  simp only [Complex.mul_I_re, Complex.mul_I_im, Complex.ofReal_re, Complex.ofReal_im,
    neg_zero, Real.exp_zero, one_mul]
  refine le_trans ?_ Real.one_sub_sq_div_two_le_cos
  change (1 : ℝ) / 2 ≤ 1 - θ ^ 2 / 2
  nlinarith [sq_le_sq' (abs_le.mp hθ).1 (abs_le.mp hθ).2]

end CoulombDynamics.Fermion
