module

public import CoulombDynamics.Fermion.VectorBounds
import Mathlib.Tactic.FieldSimp

/-!
# Sampling on a set of labelled records

Only the state is assumed alternating. The measurement is allowed to
distinguish the labels and can use any fixed subset of the records.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Matrix Fermion
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {ι R : Type*} [Fintype ι] [Fintype R] [DecidableEq R]

def sample (s : Finset R) (X : Matrix ι ι ℂ) (ψ : (R → ι) → ℂ) : (R → ι) → ℂ :=
  ∑ i ∈ s, slot i X ψ

theorem slice_mass (i : R) (ψ : (R → ι) → ℂ) :
    (∑ x, mass (fun a => ψ (Function.update x i a))) = Fintype.card ι * mass ψ := by
  have h := (exchange (ι:=ι) i).sum_comp (fun p => ‖ψ p.1‖ ^ 2)
  simp only [mass_norm_sum]
  rw [← Fintype.sum_prod_type']
  convert h using 1
  · rfl
  · simp [Fintype.sum_prod_type, Finset.mul_sum]

theorem slot_mass [DecidableEq ι] (i : R) {X : Matrix ι ι ℂ} (hX : ‖X‖ ≤ 1)
    (ψ : (R → ι) → ℂ) : mass (slot i X ψ) ≤ mass ψ := by
  cases isEmpty_or_nonempty ι with
  | inl he =>
    let : IsEmpty (R → ι) := ⟨fun x => he.false (x i)⟩
    simp [mass_norm_sum]
  | inr hn =>
    have hc : 0 < (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
    apply le_of_mul_le_mul_left _ hc
    rw [← slice_mass i, ← slice_mass i]
    refine Finset.sum_le_sum fun x _ => ?_
    let v : ι → ℂ := fun a => ψ (Function.update x i a)
    have hv : (fun a => slot i X ψ (Function.update x i a)) = X *ᵥ v := by
      funext a
      simp [slot, Matrix.mulVec, dotProduct, v]
    rw [hv, ← ampNorm_sq, ← ampNorm_sq]
    exact pow_le_pow_left₀ (ampNorm_nonneg _)
      ((l2_opNorm_mulVec X v).trans (mul_le_of_le_one_left (ampNorm_nonneg v) hX)) _

theorem covariance_swap {ψ : (R → ι) → ℂ} (h : Alternating ψ) (X : Matrix ι ι ℂ)
    (i j a b : R) :
    pair (slot i X ψ) (slot j X ψ) =
    pair (slot (Equiv.swap a b i) X ψ) (slot (Equiv.swap a b j) X ψ) := by
  by_cases hab : a = b
  · subst b
    simp
  let σ := Equiv.swap a b
  let e : Equiv.Perm (R → ι) := Equiv.arrowCongr σ.symm (Equiv.refl ι)
  have hs (k : R) : slot k X ψ ∘ e = -slot (σ k) X ψ := by
    funext x
    change slot k X ψ (x ∘ σ) = _
    rw [slot_relabel, show (fun y => ψ (y ∘ σ)) = -ψ from funext (h a b hab), slot_neg]
  rw [← pair_reindex e, hs, hs, pair_neg_left, pair_neg_right, neg_neg]

theorem covariance_distinct {ψ : (R → ι) → ℂ} (h : Alternating ψ) (X : Matrix ι ι ℂ)
    {i j a b : R} (hij : i ≠ j) (hab : a ≠ b) :
    pair (slot i X ψ) (slot j X ψ) = pair (slot a X ψ) (slot b X ψ) := by
  let k := Equiv.swap i a j
  have ha : a ≠ k := by
    exact fun he => hij ((Equiv.swap i a).injective ((Equiv.swap_apply_left i a).trans he))
  rw [covariance_swap h X i j i a, Equiv.swap_apply_left,
    covariance_swap h X a k k b, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne ha hab]

theorem sampled_mean {ψ : (R → ι) → ℂ} (h : Alternating ψ) (X : Matrix ι ι ℂ)
    (s : Finset R) (a : R) :
    (pair ψ (sample s X ψ)).re = (s.card : ℝ) * (pair ψ (slot a X ψ)).re := by
  simp only [sample, pair_sum_right]
  simp_rw [fun i => h.pair_slot_eq h X i a]
  simp

theorem sampled_square {ψ : (R → ι) → ℂ} (h : Alternating ψ) (X : Matrix ι ι ℂ)
    (s : Finset R) {a b : R} (hab : a ≠ b) :
    mass (sample s X ψ) = (s.card : ℝ) * mass (slot a X ψ) +
      s.card * ((s.card : ℝ) - 1) * (pair (slot a X ψ) (slot b X ψ)).re := by
  let d := mass (slot a X ψ)
  let c := (pair (slot a X ψ) (slot b X ψ)).re
  have hd (i : R) : (pair (slot i X ψ) (slot i X ψ)).re = d := by
    rw [covariance_swap h X i i i a, Equiv.swap_apply_left]
    rfl
  have row (i : R) (hi : i ∈ s) :
      (∑ j ∈ s, (pair (slot i X ψ) (slot j X ψ)).re) = d + (s.card - (1 : ℝ)) * c := by
    rw [← Finset.add_sum_erase _ _ hi, hd]
    have ht : ∀ j ∈ s.erase i, (pair (slot i X ψ) (slot j X ψ)).re = c := by
      intro j hj
      rw [covariance_distinct h X (Finset.mem_erase.mp hj).1.symm hab]
    rw [Finset.sum_congr rfl ht, Finset.sum_const, Finset.card_erase_of_mem hi,
      nsmul_eq_mul, Nat.cast_sub (Finset.card_pos.mpr ⟨i,hi⟩), Nat.cast_one]
  unfold mass sample
  simp only [pair_sum_left, pair_sum_right, Complex.re_sum]
  rw [Finset.sum_comm, Finset.sum_congr rfl row, Finset.sum_const, nsmul_eq_mul]
  change (s.card : ℝ) * (d + _ * c) = (s.card : ℝ) * d + _ * c
  ring

variable {n : ℕ}

theorem sample_mean {ψ : (Fin n → ι) → ℂ} (h : Alternating ψ) (X : Matrix ι ι ℂ)
    (hn : 0 < n) (s : Finset (Fin n)) :
    (pair ψ (sample s X ψ)).re = (s.card : ℝ) / n * (pair ψ (liftOne X ψ)).re := by
  let i : Fin n := ⟨0,hn⟩
  rw [sampled_mean h X s i, h.pair_liftOne_eq h X i, Fintype.card_fin]
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, zero_mul, sub_zero]
  have hn' : (n : ℝ) ≠ 0 := by positivity
  field_simp

end CoulombDynamics.Returns
