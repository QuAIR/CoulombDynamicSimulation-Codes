module

public import CoulombDynamics.Leaf.Coins
public import CoulombDynamics.Partition.Recovery

/-!
# A clean short segment from three calls

The estimate permits approximate generator blocks. The mesh error,
coefficient comparison error and first omitted Dyson degree are exposed
separately before choosing the bit counts.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Partition Set

namespace Grid

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {N p r b q : ℕ} {A h T L e : ℝ} {B : ℕ → Matrix ι ι ℂ} {F : ℝ → Matrix ι ι ℂ}

/-- Lipschitz control in normalized time. -/
def Speed (F : ℝ → Matrix ι ι ℂ) (T L : ℝ) :=
  ∀ x ∈ Icc 0 T, ∀ y ∈ Icc 0 T, ‖F x - F y‖ ≤ L * |x-y|

def localError (A h T L e : ℝ) (r p : ℕ) :=
  2 / (r:ℝ) + ((e + L*h) * 2 + A * (1/2)^p) * T

theorem cell_close (hL : 0 ≤ L) (hl : Speed F (N*h) L) (hh : 0 ≤ h)
    (hb : ∀ i < N, ‖A • B i - F (i*h)‖ ≤ e)
    (i : ℕ) (hi : i < N) (s : ℝ) (hs : s ∈ Icc 0 h) :
    ‖A • B i - F (i*h+s)‖ ≤ e + L*h := by
  have h₁ : (i:ℝ)*h ∈ Icc 0 (N*h) :=
    ⟨by positivity, mul_le_mul_of_nonneg_right (by exact_mod_cast hi.le) hh⟩
  have h₂ : (i:ℝ)*h+s ∈ Icc 0 (N*h) := by
    refine ⟨add_nonneg h₁.1 hs.1, ?_⟩
    have hc := mul_le_mul_of_nonneg_right (show (i:ℝ)+1 ≤ N by exact_mod_cast hi) hh
    linarith [hs.2]
  apply (norm_sub_le_norm_sub_add_norm_sub _ (F (i*h)) _).trans
  apply add_le_add (hb _ hi)
  apply (hl _ h₁ _ h₂).trans
  rw [show (i:ℝ)*h - (i*h+s) = -s by ring, abs_neg, abs_of_nonneg hs.1]
  exact mul_le_mul_of_nonneg_left hs.2 hL

theorem local_error (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    (hL : 0 ≤ L) (hl : Speed F (N*h) L) (hh : 0 ≤ h) (ha : 0 ≤ A)
    (hN : 0 < N) (hr : 0 < r) (hat : A * (N*h) ≤ 1/2)
    (hB : ∀ i < N, ‖B i‖ ≤ 1)
    (hb : ∀ i < N, ‖A • B i - F (i*h)‖ ≤ e) (p : ℕ) :
    ‖approximation B A (N*h) N r p - ordered F (N*h)‖ ≤ localError A h (N*h) L e r p := by
  have hg : ∀ i < N, ‖A • B i‖ ≤ A := by
    intro i hi
    rw [norm_smul, Real.norm_of_nonneg ha]
    exact mul_le_of_le_one_right ha (hB _ hi)
  apply (norm_sub_le_norm_sub_add_norm_sub _ (series (fun i => A • B i) h N p) _).trans
  exact add_le_add (approximation_error _ hN hr ha hh hB _)
    (series_error _ hF hsk hh ha hg hat (cell_close hL hl hh hb))

theorem short_error (ht : 0 ≤ T) (ht' : T ≤ 1) (hat : A*T ≤ 1/2)
    (he : 0 ≤ e) (hL : 0 ≤ L) (hN : 0 < N) (p : ℕ) :
    localError A (T/N) T L e r p ≤ 2/r + 2*(e + L/N) + (1/2)^p := by
  have h : T / N ≤ (1:ℝ)/N := div_le_div_of_nonneg_right ht' (Nat.cast_nonneg _)
  have hs : L * (T/N) ≤ L/N := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left h hL
  have h₁ : (e + L * (T/N))*2*T ≤ 2*(e + L/N) :=
    (mul_le_of_le_one_right (by positivity) ht').trans (by linarith)
  have h₂ := mul_le_of_le_one_left (show 0 ≤ (1/2:ℝ)^p by positivity)
    (show A*T ≤ 1 by linarith)
  unfold localError
  linarith

theorem unitError_antitone {x y : ℕ} (h : x ≤ y) : unitError y ≤ unitError x :=
  one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) h)

theorem unitError_shift (q d : ℕ) : unitError (q+d) = unitError q / 2^d := by
  unfold unitError
  rw [pow_add, div_mul_eq_div_div]

theorem unitError_le_one (q : ℕ) : unitError q ≤ 1 :=
  div_le_self zero_le_one (one_le_pow₀ (by norm_num))

theorem precision_bound {d : ℕ} (ht : 0 ≤ T) (ht' : T ≤ 1)
    (hat : A*T ≤ 1/2)
    (hL : 0 ≤ L) (hL' : L ≤ 2^d) (he : 0 ≤ e) (he' : e ≤ unitError (q+4))
    (hb : q+4+d ≤ b) :
    localError A (T/↑(2^b : ℕ)) T L e (2^(q+4)) (q+4) ≤ unitError q / 2 := by
  apply (short_error ht ht' hat he hL (by positivity) _).trans
  push_cast
  have hl : L / 2^b ≤ unitError (q+4) := by
    calc
      _ ≤ (2:ℝ)^d / 2^(q+4+d) :=
        (div_le_div_of_nonneg_right hL' (by positivity)).trans
          (div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_right₀ (by norm_num) hb))
      _ = _ := by rw [pow_add _ (q+4), unitError]; field_simp
  have hu : (1/2:ℝ)^(q+4) = unitError (q+4) := by rw [div_pow, one_pow]; rfl
  have hu' : 2 / (2:ℝ)^(q+4) = 2 * unitError (q+4) := by unfold unitError; ring
  rw [hu, hu']
  have h := unitError_shift q 4
  norm_num at h
  linarith [unitError_pos q]

def mesh (T : ℝ) (b : ℕ) := T / (2:ℝ)^b

theorem mesh_total (T : ℝ) (b : ℕ) : ((2^b : ℕ) : ℝ) * mesh T b = T := by
  rw [mesh]
  push_cast
  field_simp

theorem segment_error {d : ℕ} (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    (ht : 0 ≤ T) (ht' : T ≤ 1) (ha : 0 ≤ A) (hat : A*T ≤ 1/2)
    (hL : 0 ≤ L) (hL' : L ≤ 2^d) (hl : Speed F T L) (hb : q+4+d ≤ b)
    (hB : ∀ i < 2^b, ‖B i‖ ≤ 1)
    (hB' : ∀ i < 2^b, ‖A • B i - F (i * mesh T b)‖ ≤ unitError (q+4)) :
    ‖approximation B A T (2^b) (2^(q+4)) (q+4) - ordered F T‖ ≤ unitError q / 2 := by
  have h := local_error hF hsk hL (N := 2^b) (h := mesh T b)
    (by rwa [mesh_total]) (by unfold mesh; positivity) ha (by positivity)
    (r := 2^(q+4)) (by positivity) (by rwa [mesh_total]) hB hB' (q+4)
  rw [mesh_total] at h
  apply h.trans
  have he := precision_bound ht ht' hat hL hL' (unitError_pos (q+4)).le le_rfl hb
  simpa [mesh] using he

/-- Three calls recover a clean approximation, with no residual capacity
index. This lemma is applied only after constructing the half-block. -/
theorem three_call_error (W : Matrix κ κ ℂ) (E : Matrix κ ι ℂ) (M U : Matrix ι ι ℂ)
    (hW : Wᴴ * W = 1) (hE : Eᴴ * E = 1) (hU : Uᴴ * U = 1)
    (hM : Eᴴ * W * E = (2:ℂ)⁻¹ • M) (he : ‖M - U‖ ≤ unitError q / 2) :
    ‖threeCalls W E E * E - E * U‖ ≤ unitError q := by
  apply (recover_half W E M U _ hW hE hM hU he).trans
  have hs : Real.sqrt (3 + unitError q / 2) ≤ 2 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith [unitError_le_one q]
  exact (mul_le_mul_of_nonneg_left hs (half_pos (unitError_pos q)).le).trans_eq (by ring)

end Grid
end CoulombDynamics.Leaf
