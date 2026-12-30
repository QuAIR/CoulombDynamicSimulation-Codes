module

public import CoulombDynamics.Endpoints.Dimensions
public import CoulombDynamics.Endpoints.Subinterval
public import CoulombDynamics.Partition.Parameters

/-!
# Shared settings for the tree and its packed calls
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime

open Model Execution CoulombDynamics.Frame CoulombDynamics.Uniform

open Overhead

def treeSize : Overhead := 2^20 * input^5 + input

def treeFrequency : Overhead := 2^24*(treeSize+2)^6 + 393216*input^2

def treeBits (g : ℕ) : Overhead :=
  2*clockBits treeFrequency + treeSize + 4*input + const g + 20

def rowBits : Overhead := 2*input+2

variable {Q g n m b L a C q : ℕ} {δ : ℝ} {v : Mode}

theorem treeSize_eq (Q : ℕ) : treeSize Q = 2^20*Q^5+Q := rfl
theorem treeSize_ge (Q : ℕ) : Q ≤ treeSize Q := Nat.le_add_left _ _
theorem treeSize_leaves (hQ : 4 ≤ Q) : Partition.ColorWord.leafWidth Q ≤ treeSize Q :=
  (Partition.ColorWord.leafWidth_bound hQ).trans (Nat.le_add_right _ _)

theorem treeBits_eq (g Q : ℕ) :
    treeBits g Q = 2*clockBits treeFrequency Q + treeSize Q + 4*Q + g + 20 := rfl

theorem treeBits_big (g Q : ℕ) :
    Q ≤ treeBits g Q ∧ g ≤ treeBits g Q ∧ treeSize Q ≤ treeBits g Q ∧
    rowBits Q ≤ treeBits g Q ∧ 2*clockBits treeFrequency Q + 2*Q + 3 ≤ treeBits g Q := by
  rw [treeBits_eq, show rowBits Q = 2*Q+2 from rfl]
  omega

theorem tree_short (hn : 1 ≤ n) (hQ : 4 ≤ Q)
    (hd : δ ≤ 1/(v.frequency treeFrequency Q n : ℝ)) :
    δ ≤ 1/(393216*(Q:ℝ)^2) ∧ δ ≤ Partition.ColorWord.step Q ∧
    δ ≤ 1/(2^24*((treeSize Q:ℝ)+2)^6) := by
  have hf : 2^24*(treeSize Q+2)^6+393216*Q^2 ≤ v.frequency treeFrequency Q n :=
    (Nat.le_succ _).trans (Nat.le_mul_of_pos_right _ (v.scans_bounds hn).1)
  have hr : (2:ℝ)^24*(treeSize Q+2:ℝ)^6+393216*(Q:ℝ)^2 ≤ v.frequency treeFrequency Q n := by
    exact_mod_cast hf
  have h₁ : δ ≤ 1 / (393216*(Q:ℝ)^2) :=
    hd.trans (one_div_le_one_div_of_le (by positivity) ((le_add_of_nonneg_left (by positivity)).trans hr))
  exact ⟨h₁,h₁.trans (Partition.ColorWord.step_lower hQ),hd.trans
    (one_div_le_one_div_of_le (by positivity) ((le_add_of_nonneg_right (by positivity)).trans hr))⟩

theorem tree_heights {u : ℝ} {i R : ℕ}
    (hu : Height (clockBits treeFrequency Q) u)
    (hd : Height (clockBits treeFrequency Q) δ) (hr : R ≤ 2^Q) (hi : i ≤ R) :
    Height (treeBits g Q) (u+i*(δ/R)) ∧ Height (treeBits g Q) (δ/R) := by
  obtain ⟨ha,hb⟩ := subinterval_height hu hd hr hi
  have hw := (treeBits_big g Q).2.2.2.2
  exact ⟨ha.mono hw,hb.mono hw⟩

end CoulombDynamics.FinalTime
