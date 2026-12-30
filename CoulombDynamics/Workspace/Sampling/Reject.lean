module

public import CoulombDynamics.Workspace.Add
public import CoulombDynamics.Leaf.Recovery

/-!
# Coherent rejection by unary order and integer division
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Sampling

open Execution Leaf Network

variable {I : Type} [Fintype I] [DecidableEq I] {c : ℕ}

def compareCoin (z : Fin c → I) (t : ℕ) : Network I Unit :=
  if t < 2^c then ((route z).fork (constant I (digits c t))).thenNet (ge c)
  else fixed I 0

theorem run_compareCoin (z : Fin c → I) (t : ℕ) (x : Bits I) :
    (compareCoin z t).run x () = if value (x ∘ z) < t then 0 else 1 := by
  unfold compareCoin
  split
  · next h =>
    rw [run_thenNet, run_fork, run_constant, run_route, run_ge, value_digits, Nat.mod_eq_of_lt h]
    split <;> split <;> first | rfl | omega
  · next h =>
    rw [run_fixed, ite_eq_left ((value_lt _).trans_le (le_of_not_gt h))]

theorem size_compareCoin (z : Fin c → I) (t : ℕ) :
    (compareCoin z t).size ≤ 13*c^2 + 76*c + 7 := by
  unfold compareCoin
  have := size_ge c
  split <;> simp only [size_thenNet,size_fork,size_constant,size_fixed,size_route,
    Fintype.card_sum,Fintype.card_fin] <;> omega

def testOrder (z : Fin c → I) : {n : ℕ} → (Fin n → I) → (ℕ → ℕ) → Network I Unit
  | 0, _, _ => fixed I 1
  | _+1, f, t => chooseBit (bit (f 0)) (testOrder z (f ∘ Fin.succ) (fun k => t (k+1)))
      (compareCoin z (t 0))

theorem run_testOrder (z : Fin c → I) {n : ℕ} (f : Fin n → I) (t : ℕ → ℕ) (x : Bits I) :
    (testOrder z f t).run x () =
      if Grid.order n (x ∘ f) < n ∧ value (x ∘ z) < t (Grid.order n (x ∘ f)) then 0 else 1 := by
  induction n generalizing t with
  | zero => simp [testOrder]
  | succ n ih =>
    rw [testOrder,run_chooseBit,run_bit,ih,run_compareCoin,Grid.order]
    have : x (f 0) = 0 ∨ x (f 0) = 1 := by generalize x (f 0) = b; fin_cases b <;> decide
    rcases this with h|h <;> simp [h,Function.comp_def]

theorem size_testOrder (z : Fin c → I) {n : ℕ} (f : Fin n → I) (t : ℕ → ℕ) :
    (testOrder z f t).size ≤ 1+n*(26*c^2+152*c+30) := by
  induction n generalizing t with
  | zero => simp [testOrder]
  | succ n ih =>
    rw [testOrder,size_chooseBit,size_bit,Nat.succ_mul n]
    have he := size_compareCoin z (t 0)
    have := ih (f ∘ Fin.succ) (fun k => t (k+1))
    omega

def reject (p b c : ℕ) : Network (Grid.CoinWires p b c) Unit :=
  testOrder (Sum.inr ∘ Sum.inr) Sum.inl (fun k => 2^c / k.factorial)

theorem size_reject (p b c : ℕ) :
    (reject p b c).size ≤ 1+(p+1)*(26*c^2+152*c+30) :=
  size_testOrder _ _ _

theorem cut_tilt (c k : ℕ) {A T : ℝ} (h : A*T = 1/2) :
    Grid.cut (2^c) (Grid.tilt A T k) = 2^c / k.factorial := by
  have he : 2*A*T=1 := by linear_combination 2*h
  rw [Grid.cut,Grid.tilt,Grid.coefficient,he,one_pow,div_mul_eq_mul_div,one_mul,
    Nat.floor_div_eq_div]

theorem run_reject (p b c : ℕ) (x : Bits (Grid.CoinWires p b c)) {A T : ℝ} (h : A*T = 1/2) :
    (reject p b c).run x () =
      let u := Grid.coinEquiv p b c x
      let k := Grid.order (p+1) u.1
      if k < p+1 ∧ u.2.2.val < Grid.cut (2^c) (Grid.tilt A T k) then 0 else 1 := by
  dsimp only
  rw [reject,run_testOrder,cut_tilt _ _ h]
  rfl

end CoulombDynamics.Workspace.Sampling
