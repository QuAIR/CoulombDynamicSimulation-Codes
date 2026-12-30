module

public import CoulombDynamics.Leaf.Combination
public import CoulombDynamics.Leaf.GridFlow

/-!
# Binary sampling for a truncated Dyson block

A unary prefix of fair bits selects the order. Unused random times are
ignored. A separate uniform integer implements a scalar in the unit
interval by comparison, so no variable square-root rotation is required.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

namespace Grid

def order : (p : ℕ) → Word p → ℕ
  | 0, _ => 0
  | p+1, x => if x 0 = 0 then 0 else order p (fun i => x i.succ) + 1

theorem order_le (p : ℕ) (x : Word p) : order p x ≤ p := by
  induction p with
  | zero => simp [order]
  | succ p ih => rw [order]; split; omega; exact Nat.succ_le_succ (ih _)

variable {M : Type*} [AddCommMonoid M] [Module ℝ M]

def selected (p : ℕ) (f : ℕ → M) (x : Word p) :=
  if order p x < p then f (order p x) else 0

omit [Module ℝ M] in
theorem selected_succ (p : ℕ) (f : ℕ → M) (x : Word (p+1)) :
    selected (p+1) f x =
    if x 0 = 0 then f 0 else selected p (fun i => f (i+1)) (fun i => x i.succ) := by
  by_cases h : x 0 = 0 <;> simp [selected, order, h]

theorem average_bit (f : Bit → M) : average f = ((1:ℝ)/2) • (f 0 + f 1) := by
  rw [average, Fin.sum_univ_two]
  norm_num [Bit]

theorem selected_sum (p : ℕ) (f : ℕ → M) :
    average (selected p f) =
      ∑ k ∈ Finset.range p, ((1:ℝ)/2)^(k+1) • f k := by
  induction p generalizing f with
  | zero =>
    rw [show selected 0 f = fun _ => 0 by funext x; simp [selected], average_zero]
    simp
  | succ p ih =>
    rw [← average_equiv (Fin.consEquiv (fun _ : Fin (p+1) => Bit)), average_prod, average_bit]
    simp only [selected_succ, Fin.consEquiv_apply, Fin.cons_zero, Fin.cons_succ, ite_true,
      one_ne_zero, ite_false, average_const, ih]
    rw [Finset.sum_range_succ', smul_add, add_comm]
    simp only [Finset.smul_sum, smul_smul, pow_succ' _ (_+1)]
    rw [show (0:ℕ)+1=1 by rfl, pow_one]

omit [Module ℝ M] in
theorem draw_take (N n k : ℕ) (hk : k ≤ n) (f : List ℕ → M) :
    draw N n (fun xs => f (xs.take k)) = (N^(n-k)) • draw N k f := by
  induction n generalizing k f with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero hk
    simp [draw]
  | succ n ih =>
    cases k with
    | zero =>
      rw [draw_eq, draw]
      simp
    | succ k =>
      simp only [draw, Nat.succ_sub_succ_eq_sub, Finset.smul_sum]
      apply Finset.sum_congr rfl
      intro i _
      simpa using ih k (Nat.le_of_succ_le_succ hk) (fun xs => f (i :: xs))

theorem average_take {N n k : ℕ} (hN : 0 < N) (hk : k ≤ n) (f : List ℕ → M) :
    average (fun u : Fin n → Fin N => f ((sample u).take k)) =
      ((N:ℝ)^k)⁻¹ • draw N k f := by
  rw [average, ← draw_eq N n (fun xs => f (xs.take k)), draw_take N n k hk,
    Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, Nat.cast_pow, Nat.cast_pow]
  congr 1
  nth_rw 1 [← Nat.sub_add_cancel hk, pow_add]
  field_simp

def ticket (r k : ℕ) (v : M) (u : Fin r) := if u.val < k then v else 0

theorem ticket_sum {r k : ℕ} (hk : k ≤ r) (v : M) :
    average (ticket r k v) = ((k:ℝ)/r) • v := by
  have h : {i ∈ Finset.range r | i < k} = Finset.range k := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [average, Fintype.card_fin]
  unfold ticket
  rw [Fin.sum_univ_eq_sum_range (fun i => if i < k then v else 0) r, ← Finset.sum_filter, h,
    Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_comm,
    div_eq_mul_inv]

def cut (r : ℕ) (a : ℝ) := ⌊a*r⌋₊

theorem cut_le (r : ℕ) {a : ℝ} (h : a ≤ 1) : cut r a ≤ r :=
  Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg r) h)

theorem cut_error {r : ℕ} (hr : 0 < r) {a : ℝ} (ha : 0 ≤ a) :
    |(cut r a : ℝ)/r - a| ≤ 1/r := by
  have hp : (0:ℝ) < r := by positivity
  have hh : (cut r a : ℝ) / r ≤ a := (div_le_iff₀ hp).mpr (Nat.floor_le (by positivity))
  rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hh), sub_div' hp.ne',
    div_le_div_iff_of_pos_right hp]
  linarith [show a*r < (cut r a : ℝ) + 1 from Nat.lt_floor_add_one _]

end Grid
end CoulombDynamics.Leaf
