module

public import CoulombDynamics.Uniform.Formula.Stack

/-!
# A division-only rational script for a phase scale
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Formula

open Model

def power (x : Formula) (n : ℕ) := product (fun _ => x) n

@[simp] theorem eval_power (x : Formula) (n : ℕ) :
    (power x n).eval.value = x.eval.value^n := by simp [power]

theorem cost_power (x : Formula) (n : ℕ) :
    (power x n).cost ≤ 1+n*(x.cost+1) := cost_product (fun _ => x) (fun _ _ => le_rfl)

def term (m i : ℕ) :=
  ((int (-1)).power i).mul (((natural m).inv.power (2*i+1)).div (natural (2*i+1)))

def arc (m k : ℕ) := total (term m) k

def pi (b : ℕ) := (natural 4).mul ((arc 2 (b+4)).add (arc 3 (b+4)))

theorem eval_arc (m k : ℕ) : (arc m k).eval.value = (partialArc m k:ℝ) := by
  simp [arc,term,partialArc]

theorem eval_pi (b : ℕ) : (pi b).eval.value = (partialPi b:ℝ) := by
  simp [pi,eval_arc,partialPi]

theorem term_cost {i m k : ℕ} (hm : m ≤ 3) (hi : i < k) :
    (term m i).cost ≤ 16*k+16 := by
  rw [term,cost,cost_div]
  have h := cost_power (int (-1)) i
  rw [show (int (-1)).cost = 1 by decide] at h
  have ht := cost_power (natural m).inv (2*i+1)
  have hm' : (natural m).inv.cost+1 ≤ 5 := by
    rw [cost]
    have := cost_natural (show m ≤ 2^2 by omega)
    omega
  have hr := ht.trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ hm') _)
  have := cost_natural (Nat.lt_two_pow_self (n:=2*i+1)).le
  omega

theorem arc_cost {m : ℕ} (hm : m ≤ 3) (k : ℕ) :
    (arc m k).cost ≤ 1+k*(16*k+16+1) := cost_total (term m) fun _ hi => term_cost hm hi

def width (b : ℕ) := 2*(1+(b+4)*(16*(b+4)+16+1))+6

theorem pi_cost (b : ℕ) : (pi b).cost ≤ width b := by
  rw [pi,cost,cost,show (natural 4).cost = 3 by decide,width]
  have h := arc_cost (m:=2) (by decide) (b+4)
  have h' := arc_cost (m:=3) le_rfl (b+4)
  omega

end CoulombDynamics.Uniform.Formula
