module

public import CoulombDynamics.Workspace.Borrow.Boundary

/-!
# Operator error at the paired root

Keeping the palette size explicit avoids any assumption on how far the
asymptotic absorption of the outer polynomial has progressed. All
polynomial factors are kept in the final short-step allowance.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Bounds

open Execution Overhead CoulombDynamics.Partition Real
open CoulombDynamics.Partition.ColorWord

variable {N N₀ Q B M : ℕ}

def slack (B : Overhead) := 8+8*peaks B
def allowance (B U : Overhead) :=
  3*(nodes*(peaks B*U))+slack B*(4+slack B)

def tolerance (U : Overhead) (Q N : ℕ) : ℝ :=
  (U Q:ℝ)*(N:ℝ)^2*exp (-(Q:ℝ)/4)

theorem node_bound (hM : M ≤ B) (Q : ℕ) :
    nodeAllowance Q M ≤ (8+8*(B:ℝ))*exp (-(Q:ℝ)/4) := by
  have h₁ : (1/16:ℝ)^Q ≤ (1/3:ℝ)^Q := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have h₂ : 2 / (2:ℝ)^(2*Q) ≤ 2*(1/3:ℝ)^Q := by
    rw [pow_mul,div_eq_mul_inv,← inv_pow]
    gcongr
    norm_num
  have h₃ := pow_le_pow_left₀ Load.rate_pos.le Load.rate_le Q
  have h₄ : (1/3:ℝ)^Q ≤ exp (-(Q:ℝ)/4) := by
    rw [show -(Q:ℝ)/4 = Q * (-(1:ℝ)/4) by ring,exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) (by linarith [add_one_le_exp (-(1:ℝ)/4)]) _
  have h₅ : (M:ℝ) ≤ B := by exact_mod_cast hM
  calc
    _ ≤ 4*(1/3:ℝ)^Q+2*(2*(1/3:ℝ)^Q+4*(B:ℝ)*(1/3:ℝ)^Q) := by
      unfold nodeAllowance
      have := Load.rate_pos
      gcongr
    _ = (8+8*(B:ℝ))*(1/3:ℝ)^Q := by ring
    _ ≤ _ := by gcongr

theorem recovery_bound (hM : M ≤ B) (Q : ℕ) :
    nodeAllowance Q M * √(3+nodeAllowance Q M) ≤
      (8+8*(B:ℝ))*(4+(8+8*(B:ℝ)))*exp (-(Q:ℝ)/4) := by
  let a := 8+8*(B:ℝ)
  have ha : 0 ≤ a := by unfold a; positivity
  have he := node_bound hM Q
  have hx : exp (-(Q:ℝ)/4) ≤ 1 := exp_le_one_iff.mpr
    (by linarith [Nat.cast_nonneg (α:=ℝ) Q])
  have ht : nodeAllowance Q M ≤ a := he.trans (mul_le_of_le_one_right ha hx)
  have hs : √(3+nodeAllowance Q M) ≤ 4+a := by
    apply Real.sqrt_le_iff.mpr
    exact ⟨by positivity,by nlinarith [sq_nonneg a]⟩
  refine (mul_le_mul he hs (sqrt_nonneg _) (by positivity)).trans_eq ?_
  dsimp only [a]
  ring

theorem eight (h₀ : 1 ≤ N₀) (h : N ≤ N₀) : (N:ℝ)^2 ≤ (N₀:ℝ)^8 := by
  exact (pow_le_pow_left₀ (by positivity) (by exact_mod_cast h : (N:ℝ) ≤ N₀) 2).trans
    (pow_le_pow_right₀ (by exact_mod_cast h₀) (by decide))

theorem loss_le {B : Overhead} (U : Overhead) (hQ : 4 ≤ Q) (hB : 64 ≤ B Q)
    (h₀ : 1 ≤ N₀) (h : N ≤ N₀) :
    runLoss (B Q) Q (tolerance U Q N) ≤
      (allowance B U Q:ℝ)*(N₀:ℝ)^8*exp (-(Q:ℝ)/4) := by
  let x := exp (-(Q:ℝ)/4)
  let A := 8+8*(peaks B Q:ℝ)
  have hx : 0 ≤ x := (exp_pos _).le
  have hA : 0 ≤ A := by unfold A; positivity
  have hM := peaks_le hQ hB
  have hk : (innerCount Q:ℝ) ≤ nodes Q := by exact_mod_cast (innerCount_bounds hQ).2
  have he := eight h₀ h
  have hm : (outerColors (B Q) Q:ℝ) ≤ peaks B Q := by exact_mod_cast hM
  have h₁ : 1 ≤ (N₀:ℝ)^8 := one_le_pow₀ (by exact_mod_cast h₀)
  unfold runLoss outerLoss tolerance
  calc
    _ ≤ 3*((nodes Q:ℝ)*(peaks B Q*((U Q:ℝ)*(N₀:ℝ)^8*x)))+
        A*(4+A)*x := by
      refine add_le_add ?_ (recovery_bound hM _)
      unfold x
      gcongr
    _ ≤ 3*((nodes Q:ℝ)*(peaks B Q*((U Q:ℝ)*(N₀:ℝ)^8*x)))+
        A*(4+A)*x*(N₀:ℝ)^8 := by
      exact add_le_add_right (le_mul_of_one_le_right (by positivity) h₁) _
    _ = _ := by
      rw [show allowance B U Q = 3*(nodes Q*(peaks B Q*U Q)) +
        (8+8*peaks B Q)*(4+(8+8*peaks B Q)) from rfl]
      push_cast
      dsimp only [A,x]
      ring

end CoulombDynamics.Workspace.Borrow.Bounds
