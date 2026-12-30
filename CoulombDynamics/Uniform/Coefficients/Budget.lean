module

public import CoulombDynamics.Uniform.Coefficients.Prepare
public import CoulombDynamics.Execution.Polynomial

/-!
# Polynomial sizes for the two interpolation scripts
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Coefficients

open CoulombDynamics.Partition Formula

open ColorWord Execution Overhead

noncomputable section

def price (B A : Overhead) : Overhead :=
  let k := 2*input
  let t := 2*input+10
  let n := B+B*A*k^2+1
  let w := 1+k*(3*n+8)
  let u := t+(k+1)*(w+2)+10
  2*u+(k+1+1)*(u+2)+4+t

theorem price_eq (B A : Overhead) (Q : ℕ) :
    price B A Q = selectorCost (B Q) (A Q) (2*Q) (2*Q+10) + (2*Q+10) := rfl

theorem cost_le {Q : ℕ} (hQ : 4 ≤ Q) {s : Settings} {B A : Overhead}
    (hb : s.base = B Q) (ha : s.spacing = A Q) (hs : s.scale.cost ≤ 2*Q+10)
    (ht : s.active.cost ≤ 2*Q+10) : s.cost (innerCount Q) ≤ price B A Q := by
  rw [Settings.cost,hb,ha,price_eq]
  have hk := (innerCount_bounds hQ).2
  unfold selectorCost lawCost weightCost nodeSize
  dsimp only
  gcongr

theorem inner_bound {Q : ℕ} (hQ : 4 ≤ Q) :
    (inner Q).cost (innerCount Q) ≤ price (32*input) (64*input) Q := by
  have h₁ := cost_natural (Nat.lt_two_pow_self (n:=Q)).le
  have h₂ := cost_natural (Nat.lt_two_pow_self (n:=Q+1)).le
  have h₃ : (natural 2).cost = 2 := by decide
  apply cost_le hQ rfl rfl
  · change ((natural Q).div (natural (Q+1))).cost ≤ _
    rw [cost_div]
    omega
  · change ((natural 2).mul ((natural Q).div (natural (Q+1)))).inv.cost ≤ _
    rw [cost,cost,h₃,cost_div]
    omega

theorem outer_bound (B : Overhead) {Q : ℕ} (hQ : 4 ≤ Q) :
    (outer (B Q)).cost (innerCount Q) ≤ price B 64 Q := by
  apply cost_le hQ rfl rfl
  · have : (outer (B Q)).scale.cost = 5 := by change ((natural 1).div (natural 2)).cost = 5; decide
    omega
  · have : (outer (B Q)).active.cost = 1 := by change (natural 1).cost = 1; decide
    omega

end

end CoulombDynamics.Uniform.Coefficients
