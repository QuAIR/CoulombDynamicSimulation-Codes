module

public import CoulombDynamics.Leaf.Uniform

/-!
# Recovered short-segment matrix

The register sizes and the selection action are explicit. Only the
individual normalized generator calls have yet to be instantiated by
the path and data-access circuits.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Partition

namespace Grid

abbrev CoinWires (p b c : ℕ) := Fin (p+1) ⊕ (Fin (p+1) × Fin b) ⊕ Fin c

@[simp] theorem card_coinWires (p b c : ℕ) :
    Fintype.card (CoinWires p b c) = (p+1) + ((p+1)*b+c) := by
  simp [CoinWires]

def coinEquiv (p b c : ℕ) : Bits (CoinWires p b c) ≃ Coins p (2^b) (2^c) :=
  (splitBits _ _).trans (Equiv.prodCongr (Equiv.refl _)
    ((splitBits _ _).trans (Equiv.prodCongr
      ((Equiv.curry _ _ _).trans (Equiv.piCongrRight fun _ => finFunctionFinEquiv))
      finFunctionFinEquiv)))

abbrev Register (ι σ : Type*) (p b c : ℕ) := Branch ι σ p × Bits (CoinWires p b c)

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {A T L : ℝ} {b q : ℕ} {F : ℝ → Matrix ι ι ℂ}

def start (ι : Type*) (s₀ : σ) (p b c : ℕ) : ι ↪ Register ι σ p b c :=
  (branchInput ι s₀ p).trans (signalInput _ 0)

variable (V : ℕ → Counter.Call ι σ) (s₀ : σ)

def unit (A T : ℝ) (p b c : ℕ) : Matrix (Register ι σ p b c) (Register ι σ p b c) ℂ :=
  uniformSelect fun x => branch V s₀ A T (coinEquiv p b c x)

def segment (A T : ℝ) (p b c : ℕ) : Matrix (Register ι σ p b c) (Register ι σ p b c) ℂ :=
  let E := encode (start ι s₀ p b c)
  threeCalls (unit V s₀ A T p b c) E E

theorem unit_unitary (A T : ℝ) (p b c : ℕ) (hV : ∀ i, (V i)ᴴ * V i = 1) :
    (unit V s₀ A T p b c)ᴴ * unit V s₀ A T p b c = 1 :=
  uniformSelect_unitary _ fun _ => branch_unitary V s₀ A T hV _

theorem segment_unitary (A T : ℝ) (p b c : ℕ) (hV : ∀ i, (V i)ᴴ * V i = 1) :
    (segment V s₀ A T p b c)ᴴ * segment V s₀ A T p b c = 1 :=
  threeCalls_unitary _ _ _ (unit_unitary V s₀ _ _ _ _ _ hV)
    (encode_isometry _) (encode_isometry _)

theorem unit_block (ha : 0 ≤ A) (ht : 0 ≤ T) (hat : A*T ≤ 1/2) (p b c : ℕ) :
    (encode (start ι s₀ p b c))ᴴ * unit V s₀ A T p b c * encode (start ι s₀ p b c) =
      (2:ℂ)⁻¹ • approximation (fun i => block s₀ (V i)) A T (2^b) (2^c) p := by
  unfold start unit
  rw [compression_mean]
  exact (average_equiv (coinEquiv p b c) (fun u =>
    (encode (branchInput ι s₀ p))ᴴ * branch V s₀ A T u * encode (branchInput ι s₀ p))).trans
      (branch_mean V s₀ ha ht hat (by positivity) p _)

theorem segment_clean {d : ℕ} (hF : Continuous F) (hsk : ∀ t, (F t)ᴴ = -F t)
    (ht : 0 ≤ T) (ht' : T ≤ 1) (ha : 0 ≤ A) (hat : A*T ≤ 1/2)
    (hL : 0 ≤ L) (hL' : L ≤ 2^d) (hl : Speed F T L) (hb : q+4+d ≤ b)
    (hV : ∀ i, (V i)ᴴ * V i = 1)
    (hB : ∀ i < 2^b, ‖A • block s₀ (V i) - F (i * mesh T b)‖ ≤ unitError (q+4)) :
    let E := encode (start ι s₀ (q+4) b (q+4))
    ‖segment V s₀ A T (q+4) b (q+4) * E - E * ordered F T‖ ≤ unitError q := by
  have he := segment_error hF hsk ht ht' ha hat hL hL' hl hb
    (fun i _ => block_unitary_bound s₀ (V i) (hV i)) hB
  exact three_call_error _ _ _ _ (unit_unitary V s₀ _ _ _ _ _ hV) (encode_isometry _)
    (ordered_unitary hF hsk T).1 (unit_block V s₀ ha ht hat _ _ _) he

end Grid
end CoulombDynamics.Leaf
