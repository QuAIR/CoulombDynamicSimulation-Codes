module

public import CoulombDynamics.Endpoints.Returns

/-!
# An unbounded family realizing both return schedules
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Returns

open Execution Model

open Example

variable {g : ℕ}

/-- Even at zero source allowance the benchmark has admissible
instances at arbitrarily large particle counts. -/
def emptyBox (s : ℕ) (hs : 1 ≤ s) : Parameters where
  side := (s:ℝ)^2
  sources := 0
  charge := Fin.elim0
  position := Fin.elim0
  side_ge := one_le_pow₀ (by exact_mod_cast hs)
  charge_pos i := Fin.elim0 i

theorem emptyBox_allowed (s : ℕ) (hs : 1 ≤ s) (n C : ℕ) :
    (emptyBox s hs).Admissible n C := by
  refine ⟨Nat.zero_le _,?_⟩
  simpa [Parameters.total,emptyBox,Finset.sum_of_isEmpty] using (show (0:ℝ) ≤ C*n by positivity)

theorem unboundedComparison (hg : 1 ≤ g) (C : ℕ) :
    ∃ (ε₀ : ℝ) (r : Overhead), 0 < ε₀ ∧ ε₀ < 1/2 ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ → ∀ N : ℕ,
      ∃ (s : ℕ) (P : Parameters), 2 ≤ s ∧ N ≤ s^6 ∧ P.side = (s:ℝ)^2 ∧
        P.Admissible (s^6) C ∧ 2*s^6 ≤ g*modes (s^11) ∧
        ∀ b : Picture, Benchmark r P s g ε b ∧ Separated P s g b ε r := by
  obtain ⟨ε₀,r,h₁,h₂,h₃⟩ := clusteredComparison hg C
  refine ⟨ε₀,r,h₁,h₂,?_⟩
  intro ε he he' N
  obtain ⟨s₀,hs₀,ht⟩ := h₃ ε he he'
  let s := max s₀ N
  have hs : 2 ≤ s := hs₀.trans (le_max_left _ _)
  have hp : 1 ≤ s := by omega
  have hn : N ≤ s^6 := (show N ≤ s from le_max_right _ _).trans
    (Nat.le_self_pow (by decide) s)
  have hw : 2*s^6 ≤ g*modes (s^11) := by
    have h : s^6 ≤ s^11 := Nat.pow_le_pow_right hp (by decide)
    apply le_trans _ (Nat.le_mul_of_pos_left _ hg)
    unfold modes
    exact (show 2*s^6 ≤ 2*s^11+1 by omega).trans (Nat.le_self_pow (by decide) _)
  exact ⟨s,emptyBox s hp,hs,hn,rfl,emptyBox_allowed s hp _ _,hw,
    ht s (le_max_left _ _) _ rfl (emptyBox_allowed s hp _ _)⟩

end CoulombDynamics.Returns
