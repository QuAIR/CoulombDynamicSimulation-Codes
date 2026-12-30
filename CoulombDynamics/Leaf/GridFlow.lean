module

public import CoulombDynamics.Leaf.GridBounds

/-!
# Time-grid error by a finite differential identity

On each cell the polynomial has a residual consisting of the omitted
last product and the error in the generator. The latter can include an
approximate block evaluation as well as time discretization.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame Set

namespace Grid

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (G : ℕ → Matrix ι ι ℂ)
  (h : ℝ) (N p : ℕ)

def series := ∑ k ∈ Finset.range (p+1), term G h N k

def piece (s : ℝ) := ∑ k ∈ Finset.range (p+1), cell G h N k s

@[simp] theorem series_empty : series G h 0 p = 1 := by
  rw [series, Finset.sum_range_succ']
  simp

theorem piece_left : piece G h N p 0 = series G h N p := by
  simp only [piece, cell_left, series]

theorem piece_right : piece G h N p h = series G h (N+1) p := by
  simp only [piece, cell_right, series]

theorem piece_deriv (s : ℝ) :
    HasDerivAt (piece G h N p) (G N * (piece G h N p s - cell G h N p s)) s := by
  have hd := HasDerivAt.fun_sum (u := Finset.range p)
    (A := fun k => cell G h N (k+1)) (A' := fun k => G N * cell G h N k s)
    (fun k _ => cell_deriv G h N k s)
  have hf : piece G h N p = fun s => (∑ k ∈ Finset.range p, cell G h N (k+1) s) + 1 := by
    funext u
    rw [piece, Finset.sum_range_succ', cell_zero]
  apply ((show HasDerivAt (piece G h N p) _ s by rw [hf]; exact hd.add_const 1)).congr_deriv
  rw [piece, Finset.sum_range_succ, add_sub_cancel_right, Finset.mul_sum]

variable {G h N} {F : ℝ → Matrix ι ι ℂ} {A η : ℝ}

theorem piece_bound {s : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (ha : 0 ≤ A)
    (hG : ∀ i ≤ N, ‖G i‖ ≤ A) (ht : A * (N*h+s) ≤ 1/2) :
    ‖piece G h N p s‖ ≤ 2 := by
  apply (norm_sum_le _ _).trans
  exact (Finset.sum_le_sum fun k _ => cell_small hs hh ha hG ht k).trans (geometric_bound _)

def comparison (F : ℝ → Matrix ι ι ℂ) (G : ℕ → Matrix ι ι ℂ) (h : ℝ) (N p : ℕ) (s : ℝ) :=
  (ordered F (N*h+s))ᴴ * piece G h N p s

def residual (F : ℝ → Matrix ι ι ℂ) (G : ℕ → Matrix ι ι ℂ) (h : ℝ) (N p : ℕ) (s : ℝ) :=
  (ordered F (N*h+s))ᴴ *
    ((G N - F (N*h+s)) * piece G h N p s - G N * cell G h N p s)

theorem comparison_deriv (hF : Continuous F) (hs : ∀ t, (F t)ᴴ = -F t) (s : ℝ) :
    HasDerivAt (comparison F G h N p) (residual F G h N p s) s := by
  have hd := HasDerivAt.comp_const_add (N*h) s (adjoint_ordered_deriv hF hs _)
  apply (hd.mul (piece_deriv G h N p s)).congr_deriv
  simp only [residual, mul_sub, sub_mul, neg_mul, mul_assoc]
  abel

theorem residual_bound (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    {s : ℝ} (hs : 0 ≤ s) (hh : 0 ≤ h) (ha : 0 ≤ A)
    (hG : ∀ i ≤ N, ‖G i‖ ≤ A) (ht : A * (N*h+s) ≤ 1/2)
    (hg : ‖G N - F (N*h+s)‖ ≤ η) :
    ‖residual F G h N p s‖ ≤ η * 2 + A * (1/2)^p := by
  have hu : (ordered F (N*h+s))ᴴ ∈ unitaryGroup ι ℂ := by
    rw [mem_unitaryGroup_iff]
    change (ordered F (N*h+s))ᴴ * (ordered F (N*h+s))ᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact (ordered_unitary hF hsk _).1
  rw [residual, CStarRing.norm_mem_unitary_mul _ hu]
  apply (norm_sub_le _ _).trans
  exact add_le_add ((norm_mul_le _ _).trans
    (mul_le_mul hg (piece_bound p hs hh ha hG ht) (norm_nonneg _) ((norm_nonneg _).trans hg)))
    ((norm_mul_le _ _).trans
    (mul_le_mul (hG _ le_rfl) (cell_small hs hh ha hG ht p) (norm_nonneg _) ha))

def checkpoint (F : ℝ → Matrix ι ι ℂ) (G : ℕ → Matrix ι ι ℂ) (h : ℝ) (p N : ℕ) :=
  (ordered F (N*h))ᴴ * series G h N p

theorem checkpoint_step (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    (hh : 0 ≤ h) (ha : 0 ≤ A) (hG : ∀ i ≤ N, ‖G i‖ ≤ A)
    (ht : A * ((N+1:ℕ)*h) ≤ 1/2)
    (hg : ∀ s ∈ Icc 0 h, ‖G N - F (N*h+s)‖ ≤ η) :
    ‖checkpoint F G h p (N+1) - checkpoint F G h p N‖ ≤ (η * 2 + A * (1/2)^p) * h := by
  have hb (s : ℝ) (hs : s ∈ Ico 0 h) : ‖residual F G h N p s‖ ≤ η * 2 + A * (1/2)^p := by
    apply residual_bound p hF hsk hs.1 hh ha hG _ (hg s (Ico_subset_Icc_self hs))
    apply le_trans _ ht
    push_cast
    rw [add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add_right hs.2.le _) ha
  have hd := norm_image_sub_le_of_norm_deriv_le_segment'
    (fun s _ => (comparison_deriv (G := G) (h := h) (N := N) p hF hsk s).hasDerivWithinAt)
    hb h (right_mem_Icc.mpr hh)
  simpa only [comparison, checkpoint, piece_right, piece_left, add_zero, sub_zero, Nat.cast_add,
    Nat.cast_one, add_mul, one_mul] using hd

theorem series_error (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    (hh : 0 ≤ h) (ha : 0 ≤ A) (hG : ∀ i < N, ‖G i‖ ≤ A)
    (ht : A * (N*h) ≤ 1/2)
    (hg : ∀ i < N, ∀ s ∈ Icc 0 h, ‖G i - F (i*h+s)‖ ≤ η) :
    ‖series G h N p - ordered F (N*h)‖ ≤ (η * 2 + A * (1/2)^p) * (N*h) := by
  have hb : ‖checkpoint F G h p N - 1‖ ≤ (η * 2 + A * (1/2)^p) * (N*h) := by
    induction N with
    | zero => simp [checkpoint]
    | succ N ih =>
      have ht' : A * (N*h) ≤ 1/2 := by
        apply le_trans _ ht
        gcongr
        omega
      apply (norm_sub_le_norm_sub_add_norm_sub _ (checkpoint F G h p N) _).trans
      apply (add_le_add (checkpoint_step p hF hsk hh ha (fun i hi => hG i (Nat.lt_succ_of_le hi)) ht
        (hg _ (Nat.lt_succ_self _))) (ih (fun i hi => hG i (by omega)) ht'
        (fun i hi => hg i (by omega)))).trans_eq
      push_cast
      ring
  have hu := ordered_unitary hF hsk (N*h)
  rw [← CStarRing.norm_mem_unitary_mul (checkpoint F G h p N - 1) hu,
    mul_sub, checkpoint, ← Matrix.mul_assoc, show ordered F (N*h) * (ordered F (N*h))ᴴ = 1
      from hu.2, one_mul, mul_one] at hb
  exact hb

end Grid
end CoulombDynamics.Leaf
