module

public import CoulombDynamics.Endpoints.Compiler
public import CoulombDynamics.Endpoints.ScanLeaf

/-!
# Binary lengths and gate factors in a single stage
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

variable {n m g b C L Q a N q : ℕ} {p : Parameters} {T ε : ℝ} {f u : Overhead}

theorem Instance.indices (hi : Instance p n m C T ε) (r : ScalarSample p T b)
    (ht : Tuned C a (budgetLog n m T ε) Q) :
    n ≤ 2^Q ∧ m ≤ 2^Q ∧ 2*r.records n ≤ 2^Q := by
  obtain ⟨hn,hm,_⟩ := hi.scale
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) ht.index
  refine ⟨le_trans ?_ he,le_trans ?_ he,ht.records ?_⟩
  · exact_mod_cast hn
  · exact_mod_cast hm
  exact_mod_cast records_binary hn (r.records_bounds hi.electrons hi.admissible).2

theorem segmentError.ge_dyadic (hu : 1 ≤ u Q) (hN : 1 ≤ N) :
    unitError Q ≤ segmentError u Q N := by
  have h₁ : (1:ℝ) ≤ u Q := by exact_mod_cast hu
  have h₂ : (1:ℝ) ≤ N := by exact_mod_cast hN
  exact (dyadic_le_decay Q).trans (le_mul_of_one_le_left (Real.exp_pos _).le
    (one_le_mul_of_one_le_of_one_le h₁ (one_le_pow₀ h₂)))

/-- A factor per (possibly split) source or electron becomes a factor
per original electron at fixed charge and source-count constants. -/
def perElectron (C : ℕ) (u : Overhead) : Overhead := 1 + (2+3*const C)*u

theorem perElectron.ge (C Q : ℕ) (u : Overhead) : u Q ≤ perElectron C u Q := by
  change u Q ≤ 1 + (2+3*C)*u Q
  exact (Nat.le_mul_of_pos_left _ (by omega : 0 < 2+3*C)).trans (Nat.le_add_left _ _)

theorem perElectron.pos (C Q : ℕ) (u : Overhead) : 1 ≤ perElectron C u Q :=
  Nat.le_add_right 1 _

theorem perElectron.total (hN : N ≤ (2+3*C)*n) :
    N*u Q ≤ n*perElectron C u Q := by
  change N*u Q ≤ n*(1+(2+3*C)*u Q)
  apply (Nat.mul_le_mul_right _ hN).trans
  rw [Nat.mul_comm (2+3*C),Nat.mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.le_add_left _ _)

theorem serial_step {w y : ℕ} {U : Op n m g} {S : (Config n m g → ℂ) → Prop}
    (word : Code (Wires n (RecordWires m g) (Fin w)))
    (hc : Clean (legal n m g _) S (Code.compile word) U ε)
    (hw : w ≤ y) (hg : word.length ≤ n*y) :
    AtDepth S U ε y ((n:ℝ)*y) (n*y) := by
  refine AtDepth.of_program _ hc (by simpa) ?_ ((RunsIn.sequential _).weaken ?_)
  · rw [Code.length_compile]; exact_mod_cast hg
  rw [Code.length_compile]; exact hg

end CoulombDynamics.FinalTime
