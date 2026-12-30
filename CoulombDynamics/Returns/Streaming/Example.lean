module

public import CoulombDynamics.Returns.Streaming.Cluster
public import CoulombDynamics.Returns.Benchmark

/-!
# The fixed-time example with one active scan per period and explicit markers
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns.Example

open Execution Model Streaming FinalTime.Builder

variable {s n₀ C g : ℕ} {P : Parameters} {ε : ℝ} {r : Overhead}

def periodBudget (r : Overhead) : Overhead := overhead r + 1
def periodCharge (r : Overhead) : Overhead := charge r + 10

theorem active_runs (hsolve : FermionFamily g C r)
    (hs : 2 ≤ s) (hp : P.side = (s:ℝ)^2)
    (ha : P.Admissible (s^6) C) (he : 0 < ε) (he' : ε < 1/2)
    (hclose : constant C/(s:ℝ)^6 ≤ ε/4) (b : Picture) :
    let j := clusterLog s ε
    let G := returnBound (periodBudget r j) (s^6) (s^11) (s^12) P 1
    ∃ l : Run (s^6) (s^11) g (r j+1), RunSpec P b (3*ε/4) (blocks s) G l ∧
      (∀ z ∈ l, 1 ≤ z.gates.length ∧ Program.Printable (charge r j) z.gates) ∧
      Emit (s^6) (s^12) G (periodCharge r j) l := by
  have hn : 1 ≤ s^6 := Nat.succ_le_of_lt (by positivity)
  have hm : 1 ≤ s^11 := Nat.succ_le_of_lt (by positivity)
  have hk : 1 ≤ s^12 := Nat.succ_le_of_lt (by positivity)
  obtain ⟨hd,hd'⟩ := per_cut hk (by positivity : 0 < ε/2) (by linarith)
  have hj := outputLog_sufficient (s^6) (s^11) (by norm_num : (0:ℝ) ≤ 1)
    (by positivity : 0 < ε/2) hk
  have hi := pieces hsolve b hn hm ha hd hd' hj
  have herr : (↑(s^12 : ℕ):ℝ)*(ε/2 / (↑(s^12 : ℕ):ℝ)) +
      count s * smallGap s * speed P (s^6) (s^11) g ≤ 3*ε/4 := by
    rw [mul_div_cancel₀ _ (by positivity : (↑(s^12 : ℕ):ℝ) ≠ 0)]
    linarith [span_error g hs hp ha]
  have hs' : count s+1 ≤ s^6 := by
    rw [count_add_one hs]
    exact Nat.pow_le_pow_right (by omega) (by decide)
  have hx := hi.cluster (by unfold period; positivity : 0 < period s)
    (period_time hs).le (small_pos hs).le hd.le herr hs'
  rw [period_time hs] at hx
  exact hx

end CoulombDynamics.Returns.Example
