module

public import CoulombDynamics.Workspace.Borrow.Boundary

/-!
# Choosing a palette that fits the promised pairs

The child allocation determines the palette base. The reusable loader
scratch only changes the finite-size crossover, after the palette has
already been fixed. In the resulting range one extra donor per row
covers the entire loader scratch.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Bounds

open Execution Overhead CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord

def perRow (g : ℕ) (U : Overhead) : Overhead := 13+17*words+2*fields g+U+1

def base (g C c : ℕ) (U : Overhead) : Overhead :=
  64 + input + 2*const C*const c*(perRow g U+1)

def cutoff (B : Overhead) : Overhead :=
  32768*input^3*B + B*(scratch B+1) + 32*B

variable {Q B c C k n N S m q : ℕ}

theorem base_bounds (g C c : ℕ) (U : Overhead) (Q : ℕ) :
    64 ≤ base g C c U Q ∧ Q ≤ base g C c U Q ∧
      2*C*c*(perRow g U Q+1) ≤ base g C c U Q := by
  change 64 ≤ 64+Q+2*C*c*(perRow g U Q+1) ∧ Q ≤ 64+Q+2*C*c*(perRow g U Q+1) ∧
    2*C*c*(perRow g U Q+1) ≤ 64+Q+2*C*c*(perRow g U Q+1)
  omega

theorem loan_fits (hB : 0 < B) (hN : N ≤ C*n) (hk : n ≤ c*k) {d : ℕ}
    (ha : 2*C*c*(d+1) ≤ B) (hs : S*B ≤ 2*N) :
    S*d + S ≤ k := by
  apply Nat.le_of_mul_le_mul_left _ hB
  calc
    _ = (S*B)*(d+1) := by ring
    _ ≤ 2*N*(d+1) := Nat.mul_le_mul_right _ hs
    _ ≤ 2*(C*(c*k))*(d+1) := Nat.mul_le_mul_right _
      (Nat.mul_le_mul_left _ (hN.trans (Nat.mul_le_mul_left C hk)))
    _ = (2*C*c*(d+1))*k := by ring
    _ ≤ B*k := Nat.mul_le_mul_right _ ha

theorem covers (hB : 0 < B) (hb : B ≤ N) : N ≤ B*(2*N/B) := by
  have := Nat.div_add_mod (2*N) B
  have := Nat.mod_lt (2*N) hB
  omega

variable {B U : Overhead}

theorem large (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hn : cutoff B Q ≤ n) (hN : n ≤ 2*N) :
    64*Q*outerColors (B Q) Q ≤ N ∧ B Q ≤ N ∧
    scratch B Q+1 ≤ 2*N/(B Q) ∧ 32*(B Q) ≤ n := by
  change 32768*Q^3*B Q+B Q*(scratch B Q+1)+32*B Q ≤ n at hn
  have h₁ : 64*Q*outerColors (B Q) Q ≤ N := by
    apply (Nat.mul_le_mul_left (64*Q) (outerColors_bounds hQ hB).2).trans
    have he : 32768*Q^3*B Q = 2*(64*Q*(256*B Q*Q^2)) := by ring
    omega
  refine ⟨h₁,by omega,?_,by omega⟩
  rw [Nat.le_div_iff_mul_le (by omega : 0 < B Q),Nat.mul_comm]
  omega

theorem donor_bits (hQ : 4 ≤ Q) (hB : 64 ≤ B Q) (hq : q ≤ Q) (hm : m ≤ 2^Q)
    (hs : scratch B Q+1 ≤ S) (g : ℕ) (U : Overhead) :
    borrowSize (binary Q) Q q (B Q) (words Q) m g S (S*U Q) ≤ S*perRow g U Q := by
  unfold borrowSize bitBudget donorBits
  have h₁ := (scratch_le hQ hB hq).trans (show scratch B Q ≤ S by omega)
  have h₂ := fields_le hm g
  calc
    _ ≤ S*(13+17*words Q+2*fields g Q)+S*U Q+S := by gcongr
    _ = _ := by
      change _ = S*(13+17*words Q+2*fields g Q+U Q+1)
      ring

theorem ample (hQ : 4 ≤ Q) (g : ℕ) (U : Overhead)
    (hn : cutoff (base g C c U) Q ≤ n) (hN : n ≤ 2*N) (hC : N ≤ C*n)
    (hk : n ≤ c*k) :
    let B := base g C c U
    let S := 2*N/(B Q)
    64*Q*outerColors (B Q) Q ≤ N ∧ N ≤ B Q*S ∧ scratch B Q+1 ≤ S ∧
      32*B Q ≤ n ∧ S*perRow g U Q+S ≤ k := by
  let B := base g C c U
  obtain ⟨hB,_,hd⟩ := base_bounds g C c U Q
  obtain ⟨h₀,h₁,h₂,h₃⟩ := large hQ hB hn hN
  exact ⟨h₀,covers (by omega) h₁,h₂,h₃,loan_fits (by omega) hC hk hd
    (Nat.div_mul_le_self (2*N) (B Q))⟩

end CoulombDynamics.Workspace.Borrow.Bounds
