module

public import CoulombDynamics.Leaf.TapeSize
public import CoulombDynamics.Endpoints.Stage

/-!
# Local time and grid sizes

The local step limit depends only on physical cutoff, degree and window
size. It is independent of the precision used for evaluating a path.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model CoulombDynamics.FinalTime

namespace Rates

variable {m n q w G N b H : ℕ} {δ : ℝ}

def mass (z : FinalTime.Stage) (m q : ℕ) : ℝ :=
  match z with
  | .bare => bareCost m q
  | .central | .rotation => 2*q

def rate (z : FinalTime.Stage) (w m q : ℕ) := groupCost w q (mass z m q)
def speed (z : FinalTime.Stage) (w n m q b : ℕ) : ℝ :=
  match z with
  | .bare => 2^b * maximalGap n m * rate .bare w m q
  | .rotation => (q:ℝ)^2 * groupCost w q 1
  | .central => maximalGap n m * rate .central w m q

theorem mass_pos (z : FinalTime.Stage) (m : ℕ) (hq : 1 ≤ q) : 0 < mass z m q := by
  cases z
  · exact bareCost_pos _ _
  · change (0:ℝ) < 2*q
    positivity
  · change (0:ℝ) < 2*q
    positivity

theorem mass_le (z : FinalTime.Stage) (hm : (m : ℝ) ≤ 2^G) (hq : 1 ≤ q) (hG : q ≤ G) :
    mass z m q ≤ 2^17 * ((G : ℝ)+2)^3 := by
  have hq' : (q:ℝ) ≤ G := by exact_mod_cast hG
  have ht : (2:ℝ)*q ≤ 2^17 * ((G:ℝ)+2)^3 := by
    have h := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ G+2) (by decide : 1 ≤ 3)
    rw [pow_one] at h
    linarith
  cases z with
  | bare =>
    have hp := position_upper hq
    unfold labelWidth at hp
    have hp' : (Fintype.card (Position q) : ℝ) ≤ 4*((G:ℝ)+2) := by linarith
    have hs : (shellCount (2*m) : ℝ) ≤ G+2 := by
      rw [add_comm]
      exact_mod_cast shellCount_budget hm
    calc
      _ ≤ 8192*((G:ℝ)+2) * (4*((G:ℝ)+2))^2 := by
        simp only [mass,bareCost]
        gcongr
      _ = _ := by ring
  | rotation | central => exact ht

theorem rate_le (z : FinalTime.Stage) (hm : (m : ℝ) ≤ 2^G) (hq : 1 ≤ q) (hG : q ≤ G) (w : ℕ) :
    rate z w m q ≤ 2^19 * ((w : ℝ)+1) * ((G:ℝ)+2)^4 := by
  have hq' : (q:ℝ)+1 ≤ G+2 := by
    have : (q:ℝ) ≤ G := by exact_mod_cast hG
    linarith
  have ha := mass_pos z m hq
  have ht := mass_le z hm hq hG
  calc
    _ ≤ 2*((G:ℝ)+2) * (2*((w:ℝ)+1) * (2^17 * ((G:ℝ)+2)^3)) := by
      unfold rate groupCost levelCost
      gcongr
    _ = _ := by ring

theorem short_of (z : FinalTime.Stage) (hm : (m : ℝ) ≤ 2^G) (hq : 1 ≤ q) (hG : q ≤ G)
    (hd : δ ≤ 1/(2^20*((w:ℝ)+1)*((G:ℝ)+2)^4)) :
    δ * rate z w m q ≤ 1/2 := by
  apply (mul_le_mul_of_nonneg_right hd (groupCost_pos (mass_pos z m hq) w q).le).trans
  rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
  have ha := rate_le z hm hq hG w
  unfold rate at ha
  linarith

theorem short_scan (z : FinalTime.Stage) (hm : (m : ℝ) ≤ 2^G) (hq : 1 ≤ q) (hG : q ≤ G)
    (hN : 1 ≤ N) (hd : δ ≤ 1/((N:ℝ)*2^24*((G:ℝ)+2)^5)) :
    δ * rate z N m q ≤ 1/2 := by
  apply short_of z hm hq hG
  apply hd.trans
  apply one_div_le_one_div_of_le (by positivity)
  have hn : (1:ℝ) ≤ N := by exact_mod_cast hN
  have h₁ : (2:ℝ)^20*(N+1) ≤ N*2^24 := by linarith
  have h₂ := pow_le_pow_right₀ (by linarith : (1:ℝ) ≤ G+2) (by decide : 4 ≤ 5)
  exact mul_le_mul h₁ h₂ (by positivity) (by positivity)

theorem short_window (z : FinalTime.Stage) (hm : (m : ℝ) ≤ 2^G) (hq : 1 ≤ q) (hG : q ≤ G)
    (hw : w ≤ G) (hd : δ ≤ 1/(2^24*((G:ℝ)+2)^6)) :
    δ * rate z w m q ≤ 1/2 := by
  apply short_of z hm hq hG
  apply hd.trans
  apply one_div_le_one_div_of_le (by positivity)
  have hw' : (w:ℝ)+1 ≤ G+2 := by
    have : (w:ℝ) ≤ G := by exact_mod_cast hw
    linarith
  calc
    _ ≤ 2^20*((G:ℝ)+2)*((G:ℝ)+2)^4 := by gcongr
    _ = 2^20*((G:ℝ)+2)^5 := by ring
    _ ≤ _ := mul_le_mul (by norm_num) (pow_le_pow_right₀ (by linarith) (by decide))
      (by positivity) (by positivity)

end Rates
end CoulombDynamics.Leaf
