module

public import CoulombDynamics.Partition.Parameters

/-!
# Color extrapolation with the logarithmic cut and explicit palettes

The statements include locally uniform seeds, the full product measure,
and the integer choice of parameters used at every internal tree node.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ColorWord

open Finset Matrix Real
open scoped Matrix.Norms.L2Operator

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι] [DecidableEq ι]
  {B A K slots q P : ℕ} {ξ L T H₀ r : ℝ} {G : Table V ι}

/-- Restrict a physical support table to nonempty supports. -/
def nonemptyTable (F : Finset V → ℝ → Matrix ι ι ℂ) : Table V ι := fun e => F e.val

omit [Fintype ι] [DecidableEq ι] [DecidableEq V] in
theorem full_nonempty (F : Finset V → ℝ → Matrix ι ι ℂ)
    (hF : ∀ t, F ∅ t = 0) (t : ℝ) :
    full (nonemptyTable F) t = ∑ s, F s t := by
  let s := univ.filter (Finset.Nonempty (α := V))
  have h : ∀ x, x ∈ s ↔ x.Nonempty := by simp [s]
  rw [← sum_subset (subset_univ s) (f := fun x => F x t) (by
    intro x _ hx
    rw [h] at hx
    rw [not_nonempty_iff_eq_empty.mp hx, hF])]
  exact (sum_subtype s h (fun x => F x t)).symm

variable [NeZero B] [NeZero A]

/-- Color extrapolation for arbitrary exact `2*q*P`-wise uniform samples. -/
theorem color_extrapolation {Y : ℕ → Type*} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    {C : ∀ j, Y j → V → ZMod (colorNode B A j)}
    (hB : 2 ≤ B) (hr : 1 ≤ r) (hA : (A : ℝ) = 64 * r ^ 2)
    (hq : 4 ≤ q) (hH : 8 * q ≤ H₀) (hL : L = H₀ / (4 * q))
    (hK : K = nodeCount q (logCut q L))
    (hb : q ≤ peak B A K) (hslots : (peak B A K : ℝ) ≤ slots / H₀)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T)
    (ht : T ≤ √((q : ℝ) / peak B A K) / 3072)
    (hs : Fintype.card V ≤ slots) (hg : Smooth G) (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin K, LocalLaw (C j.val) (2 * q * P)) :
    ‖(∑ j ∈ range K, weight B A K j • mean (Y j) _ (fun w => colorPath G (C j w) T)) -
      path G T‖ ≤ 4 * (1 / 16) ^ q ∧
    (∑ j ∈ range K, |weight B A K j|) ≤ 1 + 1 / (4 * r ^ 2) := by
  have ha : 64 ≤ A := by
    have : 64 ≤ (A : ℝ) := by nlinarith
    exact_mod_cast this
  have p : Palette B A K q (logCut q L) (peak B A K) := by
    rw [hK]
    exact general_palette hB ha _ _
  have h := general_regime hq hH hL hξ.le hξ' (Nat.cast_le.mpr hb) hslots hT ht
  have he := h.color_extrapolation p hs hg hG hC
  refine ⟨he.1, he.2.trans_eq ?_⟩
  rw [hA]
  field_simp
  ring

/-- The literal product-measure form, with all colorings averaged. -/
theorem iid_extrapolation
    (hB : 2 ≤ B) (hr : 1 ≤ r) (hA : (A : ℝ) = 64 * r ^ 2)
    (hq : 4 ≤ q) (hH : 8 * q ≤ H₀) (hL : L = H₀ / (4 * q))
    (hK : K = nodeCount q (logCut q L))
    (hb : q ≤ peak B A K) (hslots : (peak B A K : ℝ) ≤ slots / H₀)
    (hξ : 0 < ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T)
    (ht : T ≤ √((q : ℝ) / peak B A K) / 3072)
    (hs : Fintype.card V ≤ slots) (hg : Smooth G) (hG : Bounded slots P ξ T G) :
    ‖(∑ j ∈ range K, weight B A K j •
      mean (V → ZMod (colorNode B A j)) _ (fun c => colorPath G c T)) - path G T‖ ≤
      4 * (1 / 16) ^ q ∧
    (∑ j ∈ range K, |weight B A K j|) ≤ 1 + 1 / (4 * r ^ 2) :=
  color_extrapolation (C := fun _ c => c) hB hr hA hq hH hL hK hb hslots hξ hξ' hT ht
    hs hg hG (fun _ => LocalLaw.iid _ _ _)

theorem inner_extrapolation {Q : ℕ} [NeZero Q]
    {Y : ℕ → Type*} [∀ j, Fintype (Y j)] [∀ j, Nonempty (Y j)]
    {C : ∀ j, Y j → V → ZMod (colorNode (32 * Q) (64 * Q) j)}
    (hQ : 4 ≤ Q) (hslots : 64 * Q * maxColors Q ≤ slots)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q)
    (hs : Fintype.card V ≤ slots) (hg : Smooth G) (hG : Bounded slots P ξ T G)
    (hC : ∀ j : Fin (innerCount Q), LocalLaw (C j.val) (2 * Q * P)) :
    ‖extrapolate (32 * Q) (64 * Q) (innerCount Q) Y _
      (trajectories (innerCount Q) C G T) - path G T‖ ≤ 4 * (1 / 16) ^ Q :=
  (inner_regime hQ hslots hξ hξ' hT ht).color_error (inner_palette hQ) hs hg hG hC

end CoulombDynamics.Partition.ColorWord
