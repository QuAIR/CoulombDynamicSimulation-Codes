module

public import CoulombDynamics.Fermion.Packed

/-!
# Response under a common translation

The active substitution list isolates the rows of the collision matrix.
The other columns are plane waves, whose direct and exchange terms both
vanish. The only remaining dependence on the center is in the source term.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Record Parameters)

namespace CoulombDynamics.Fermion

variable {m n g k W : ℕ}

theorem Narrow.translate {x : Record m g → ℂ} (hx : Narrow W x) (y : Fin 3 → ℝ) :
    Narrow W (translate y x) := by
  obtain ⟨S,hS,hs⟩ := hx
  exact ⟨S,hS,fun i hi => by rw [Fermion.translate, hs i hi, mul_zero]⟩

namespace Companions

variable (D : Companions n m g k)

def translated (y : Fin 3 → ℝ) : Companions n m g k where
  occ i := translate y (D.occ i)
  emp a := translate y (D.emp a)
  index := D.index
  normalized := translate_orthonormal D.normalized y
  empty_normalized := translate_orthonormal D.empty_normalized y
  separated i a x := by
    rcases D.separated i a x with h | h <;> simp [translate, h]

theorem translated_mix (y : Fin 3 → ℝ) (z : ℂ) (a : Fin k) :
    (D.translated y).mix z a = translate y (D.mix z a) := by
  funext i
  simp only [mix, active, translated, translate, Pi.smul_apply, Pi.add_apply, smul_eq_mul]
  ring

theorem translated_fits (h : D.Fits W) (y : Fin 3 → ℝ) : (D.translated y).Fits W := by
  refine ⟨fun i => (h.1 i).translate y, fun i z => ?_⟩
  rw [D.translated_mix]
  exact (h.2 i z).translate y

theorem selected_sum (f : Fin n → ℝ)
    (h : ∀ i, (∀ a, D.index a ≠ i) → f i = 0) :
    ∑ i, f i = ∑ a, f (D.index a) := by
  have hs : univ.image D.index ⊆ univ := Finset.subset_univ _
  rw [← Finset.sum_subset hs, Finset.sum_image D.index.injective.injOn]
  intro i _ hi
  exact h i (fun a ha => hi (mem_image.mpr ⟨a,mem_univ _,ha⟩))

/-- Sum of the direct-minus-exchange terms on the selected ordered pairs. -/
def pairEffect (p : Parameters) (t : ℝ) : ℝ :=
  ∑ a, ∑ b, (collision p t (D.active a) (D.active b) (D.emp a)).re

def readout (p : Parameters) (t : ℝ) : ℝ :=
  (response p t D.observable (slater D.occ) (slater D.occ)).re

theorem readout_continuous (p : Parameters) : Continuous (D.readout p) :=
  Complex.continuous_re.comp (continuous_response _ _ _ _)

theorem readout_selected (p : Parameters) (t : ℝ) :
    D.readout p t =
      2 * ((∑ a, ∑ i, (collision p t (D.active a) (D.occ i) (D.emp a)).re) -
        ∑ a, (fixedContribution p t (D.active a) (D.emp a)).re) := by
  rw [readout, orbital_response p t D.observable_hermitian D.normalized D.observable_on,
    D.selected_sum (fun i => ∑ j, (collision p t (D.occ i) (D.occ j) (D.companion i)).re)
      (fun i hi => by simp [D.companion_idle hi]),
    D.selected_sum (fun i => (fixedContribution p t (D.occ i) (D.companion i)).re)
      (fun i hi => by simp [D.companion_idle hi])]
  simp only [D.companion_active, active]

theorem translated_readout (p : Parameters) (t : ℝ) (y : Fin 3 → ℝ)
    (hidle : ∀ i, (∀ a, D.index a ≠ i) → ∃ s, D.occ i = basis s) :
    (D.translated y).readout p t =
      2 * (D.pairEffect p t - ∑ a, (fixedContribution p t
        (translate y (D.active a)) (translate y (D.emp a))).re) := by
  rw [readout_selected]
  simp only [active, translated, translated_collision, pairEffect]
  congr 2
  refine Finset.sum_congr rfl fun a _ => D.selected_sum _ ?_
  intro i hi
  obtain ⟨s,hs⟩ := hidle i hi
  rw [hs, spectator_collision _ _ _ (D.separated (D.index a) a), Complex.zero_re]

theorem translated_sum (p : Parameters) (t : ℝ) (d : ℕ)
    (hidle : ∀ i, (∀ a, D.index a ≠ i) → ∃ s, D.occ i = basis s)
    (hnuc : ∀ a, ∑ j : Fin d, fixedContribution p t
        (translate (center j) (D.active a)) (translate (center j) (D.emp a)) = 0) :
    ∑ j : Fin d, (D.translated (center j)).readout p t =
      (d : ℝ) * (2 * D.pairEffect p t) := by
  simp only [D.translated_readout p t _ hidle, ← Finset.mul_sum, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [Finset.sum_comm]
  simp only [← Complex.re_sum, hnuc, Complex.zero_re, Finset.sum_const_zero]
  ring

end Companions

end CoulombDynamics.Fermion
