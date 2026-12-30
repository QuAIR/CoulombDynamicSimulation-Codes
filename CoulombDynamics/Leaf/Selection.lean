module

public import CoulombDynamics.Leaf.Segment

/-!
# Selecting an ordered product with one signal and one flag

The order and time choices are retained as external controls. Each
branch calls the padded list on a shared signal, with the counter width
fixed by the largest allowed order.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame
open scoped Kronecker

namespace Grid

variable {ι σ : Type*} [Fintype ι] [DecidableEq ι] [Fintype σ] [DecidableEq σ]
  {N p r : ℕ} {A T : ℝ}

def capacity (p : ℕ) := 2 ^ Nat.clog 2 (p+1)

instance capacity_neZero (p : ℕ) : NeZero (capacity p) := by
  unfold capacity
  infer_instance

def times (u : Coins p N r) := sortTimes ((sample u.2.1).take (order (p+1) u.1))

theorem times_length (u : Coins p N r) : (times u).length = order (p+1) u.1 := by
  simp [times, sortTimes, sample, min_eq_left (order_le (p+1) u.1)]

def flag (A T : ℝ) (u : Coins p N r) : QubitOp :=
  let k := order (p+1) u.1
  if k < p+1 ∧ u.2.2.val < cut r (tilt A T k) then 1 else notPulse.matrix

theorem flag_unitary (A T : ℝ) (u : Coins p N r) : (flag A T u)ᴴ * flag A T u = 1 := by
  unfold flag
  dsimp only
  split
  · simp
  · exact notPulse.unitary.1

abbrev Branch (ι σ : Type*) (p : ℕ) := ((ι × σ) × Fin (capacity p)) × Bit

variable (V : ℕ → Counter.Call ι σ) (s₀ : σ)

def words (u : Coins p N r) : List (Counter.Call ι σ) :=
  (times u).map V ++ List.replicate (p+1-order (p+1) u.1) 1

omit [Fintype ι] [Fintype σ] in
theorem words_length (u : Coins p N r) : (words V u).length = p+1 := by
  simp only [words, List.length_append, List.length_map, times_length, List.length_replicate]
  exact Nat.add_sub_of_le (order_le _ _)

def branch (A T : ℝ) (u : Coins p N r) : Matrix (Branch ι σ p) (Branch ι σ p) ℂ :=
  Counter.compressed s₀ (capacity p) (words V u) ⊗ₖ flag A T u

def branchInput (ι : Type*) (s₀ : σ) (p : ℕ) : ι ↪ Branch ι σ p :=
  ((signalInput ι s₀).trans (signalInput _ 0)).trans (signalInput _ 0)

theorem words_unitary (hV : ∀ i, (V i)ᴴ * V i = 1) (u : Coins p N r) :
    ∀ W ∈ words V u, Wᴴ * W = 1 := by
  intro W hw
  rcases List.mem_append.mp hw with hm | hr
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp hm
    exact hV i
  · rw [(List.mem_replicate.mp hr).2]
    simp

theorem branch_unitary (A T : ℝ) (hV : ∀ i, (V i)ᴴ * V i = 1) (u : Coins p N r) :
    (branch V s₀ A T u)ᴴ * branch V s₀ A T u = 1 := by
  rw [branch, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul,
    Counter.compressed_unitary _ _ (words_unitary V hV u), flag_unitary, Matrix.one_kronecker_one]

theorem words_block (u : Coins p N r) :
    block s₀ (block (0 : Fin (capacity p)) (Counter.compressed s₀ (capacity p) (words V u))) =
      word (fun i => block s₀ (V i)) ((sample u.2.1).take (order (p+1) u.1)) := by
  have h : (words V u).length ≤ capacity p := by
    rw [words_length]
    exact Counter.bit_capacity _
  rw [Counter.compressed_block s₀ _ h]
  simp [words, times, word, Function.comp_def]

theorem branch_block (A T : ℝ) (u : Coins p N r) :
    (encode (branchInput ι s₀ p))ᴴ * branch V s₀ A T u * encode (branchInput ι s₀ p) =
      outcome (fun i => block s₀ (V i)) A T u := by
  ext x y
  rw [compression_apply]
  change Counter.compressed s₀ (capacity p) (words V u) ((x,s₀),0) ((y,s₀),0) *
    flag A T u 0 0 = _
  have hb := congrArg (fun M : Matrix ι ι ℂ => M x y) (words_block V s₀ u)
  simp only [block_apply] at hb
  rw [hb]
  simp only [outcome, flag, selected, ticket]
  split_ifs <;> simp [notPulse_matrix, show flipBit 0 = 1 by rfl] <;> omega

theorem branch_mean (ha : 0 ≤ A) (ht : 0 ≤ T) (hat : A*T ≤ 1/2)
    (hN : 0 < N) (p r : ℕ) :
    average (fun u : Coins p N r =>
      (encode (branchInput ι s₀ p))ᴴ * branch V s₀ A T u * encode (branchInput ι s₀ p)) =
      (2:ℂ)⁻¹ • approximation (fun i => block s₀ (V i)) A T N r p := by
  simp_rw [branch_block]
  exact outcome_mean _ ha ht hat hN _ _

end Grid
end CoulombDynamics.Leaf
