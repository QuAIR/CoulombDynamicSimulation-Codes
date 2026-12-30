module

public import CoulombDynamics.Leaf.Attempt

/-!
# Dynamic lookup in polynomial-size integer tables

The index is compared to each row number. Only the chosen row changes
the result. Indexing an empty or short table returns the default.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


namespace Expr

variable {I : Type} (x : Expr I) (f : ℕ → Expr I) (z : Expr I)

def table : ℕ → Expr I
  | 0 => z
  | k+1 => choose (equal x (lit k)) (f k) (table k)

theorem table_read (k : ℕ) (ρ : I → ℤ) {j : ℕ} (hx : eval ρ x = j) :
    eval ρ (table x f z k) = if j < k then eval ρ (f j) else eval ρ z := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    rw [table,eval_choose,eval_equal,eval_lit,hx,ih]
    by_cases he : j = k
    · subst j
      simp
    · rw [ite_eq_right (by exact_mod_cast he : (j:ℤ) ≠ k),ite_eq_right (by decide : ¬(1:ℤ) ≤ 0)]
      simp only [show j < k + 1 ↔ j < k by omega]

theorem table_weight (k : ℕ) {s : ℕ} (h : ∀ i, i < k → (f i).weight ≤ s) :
    (table x f z k).weight ≤ z.weight + k*(2*x.weight+2*k+s+12) := by
  induction k with
  | zero => simp [table]
  | succ k ih =>
    specialize ih (fun i hi => h i (by omega))
    have hf := h k (by omega)
    have hl : (lit (I:=I) k).weight ≤ k+1 := by
      rw [weight_lit,Int.natAbs_natCast]
      exact Nat.add_le_add_right (Nat.log_le_self _ _) _
    rw [table]
    simp only [choose,equal,ge,weight_branch,weight_one,weight_zero]
    have hm := Nat.mul_le_mul_left k (show 2*x.weight+2*k+s+12 ≤ 2*x.weight+2*(k+1)+s+12
      by omega)
    rw [Nat.succ_mul]
    omega

def lookup {k : ℕ} (v : Fin k → Expr I) (x : Natural I) (z : Expr I) :=
  table x.term (fun i => if h : i < k then v ⟨i,h⟩ else z) z k

theorem lookup_value {k : ℕ} (v : Fin k → Expr I) (x : Natural I) (z : Expr I)
    (ρ : I → ℤ) :
    eval ρ (lookup v x z) =
      if h : x.value ρ < k then eval ρ (v ⟨_,h⟩) else eval ρ z := by
  rw [lookup,table_read _ _ _ _ _ (Natural.read ρ x)]
  split <;> simp_all

theorem lookup_weight {k : ℕ} (v : Fin k → Expr I) (x : Natural I) (z : Expr I)
    {s : ℕ} (h : ∀ i, (v i).weight ≤ s) :
    (lookup v x z).weight ≤ z.weight + k*(2*x.term.weight+2*k+s+12) := by
  apply table_weight
  intro i hi
  rw [dite_eq_left hi]
  exact h _

end Expr

namespace Natural

def powerTwo {I : Type} (k : ℕ) (x : Natural I) :=
  ofTerm (Expr.table x.term (fun i => Expr.lit ((2:ℤ)^i)) 1 k)

variable {I : Type} (k : ℕ) (x : Natural I)

theorem powerTwo_value (ρ : I → ℤ) (h : x.value ρ < k) :
    (powerTwo k x).value ρ = 2^x.value ρ := by
  rw [powerTwo,value_ofTerm,Expr.table_read _ _ _ _ _ (read ρ x),ite_eq_left h,Expr.eval_lit]
  exact_mod_cast Int.toNat_natCast (2^x.value ρ)

theorem powerTwo_weight :
    (powerTwo k x).term.weight ≤ 2*(1 + k*(2*x.term.weight+2*k+k+12))+3 := by
  have h := Expr.table_weight x.term (fun i => Expr.lit ((2:ℤ)^i)) 1 k (s:=k)
    (fun i hi => (Expr.lit_bound (k:=i) (by simp)).trans hi)
  simp only [powerTwo,ofTerm,Expr.pos,Expr.weight_branch,Expr.weight_zero]
  rw [Expr.weight_one] at h
  omega

end Natural
end CoulombDynamics.Leaf
