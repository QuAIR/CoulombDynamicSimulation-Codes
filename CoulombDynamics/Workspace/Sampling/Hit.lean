module

public import CoulombDynamics.Workspace.Sampling.Tally

/-!
# Locating the block of equal entries at a given rank
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Sampling

open Execution Leaf Network

open Grid

variable {p b c : ℕ}

def above (p b c : ℕ) (i j : Fin (p+1)) (s : Bool) :=
  ((constant (CoinWires p b c) (digits (p+1) i.val)).fork (tally p b c s j)).thenNet (ge (p+1))

def hit (p b c : ℕ) (i j : Fin (p+1)) :=
  (above p b c i j true).times (above p b c i j false).negate

theorem run_hit (i j : Fin (p+1)) (x : Bits (CoinWires p b c)) :
    (hit p b c i j).run x () = 1 ↔
      let u := coinEquiv p b c x
      (Grid.times u)[i.val]? = some (u.2.1 j).val := by
  have hi : i.val < 2^(p+1) := i.isLt.trans Nat.lt_two_pow_self
  simp only [hit,above,run_times,run_negate,run_thenNet,run_fork,run_constant,run_ge,
    value_digits,Nat.mod_eq_of_lt hi,run_tally,Grid.times,← rank_sort,pred,
    Bool.false_eq_true,ite_false,ite_true]
  have he (m n k : ℕ) :
      (if m ≤ k then (1:Bit) else 0) * ((if n ≤ k then 1 else 0)+1) = 1 ↔
        m ≤ k ∧ k < n := by
    by_cases h : m ≤ k <;> by_cases hn : n ≤ k <;>
      simp [h,hn,← not_le]
  exact he _ _ _

def aboveCost (p b : ℕ) := p+1+tallyCost p b+(13*(p+1)^2+72*(p+1)+7)+(p+1+(p+1))

theorem size_above (p b c : ℕ) (i j : Fin (p+1)) (s : Bool) :
    (above p b c i j s).size ≤ aboveCost p b := by
  simp only [above,aboveCost,size_thenNet,size_fork,size_constant,Fintype.card_sum,Fintype.card_fin]
  gcongr
  · exact size_tally _ _ _ _ _
  · exact size_ge _

theorem size_hit (p b c : ℕ) (i j : Fin (p+1)) :
    (hit p b c i j).size ≤ 2*aboveCost p b + 12 := by
  have ht := size_above p b c i j true
  have hf := size_above p b c i j false
  rw [hit,size_times,size_negate]
  omega

end CoulombDynamics.Workspace.Sampling
