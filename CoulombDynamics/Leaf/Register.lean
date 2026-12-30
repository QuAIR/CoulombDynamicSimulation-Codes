module

public import CoulombDynamics.Leaf.Delivery
public import CoulombDynamics.Leaf.MaskScript
public import CoulombDynamics.Leaf.DriverCost

/-!
# The mutable registers of a cached walk

At most one transfer address is used per edge. Each open bracket
reserves one integer kinetic snapshot until its two children have
finished. Rational scaling is applied only when the gap is read.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Leaf.Expr

abbrev Mark (q : ℕ) := Fin (2*q+4)
abbrev Memo (q : ℕ) := Mark q → ℤ
abbrev Register (q : ℕ) := (Position q × Fin 3) ⊕ (Fin q × Bool) ⊕ Mark q

namespace Walk

variable {m q k : ℕ} {x : Position q → Lattice} {r : Reel m} {z : Memo q}

def Legal (m : ℕ) (x : Position q → Lattice) := ∀ i, boxRadius (x i) ≤ m

def quantity (x : Position q → Lattice) : ℕ :=
  ∑ i, ∑ a, (x i a).natAbs ^ 2

def store (x : Position q → Lattice) (r : Reel m) (z : Memo q) : Register q → ℤ
  | .inl (i,j) => x i j
  | .inr (.inl (i,b)) => if b then (r i.val).2.val else (r i.val).1.val
  | .inr (.inr a) => z a

def limit (m q : ℕ) :=
  m + (Fintype.card (Position q))*3*m^2 + capacity m + binarySize (shellCount (2*m))

theorem quantity_real (x : Position q → Lattice) :
    (quantity x:ℝ) = ∑ i, Model.sq (x i) := by
  simp [quantity,Model.sq]

theorem Legal.quantity_le (h : Legal m x) :
    quantity x ≤ Fintype.card (Position q)*3*m^2 := by
  calc
    _ ≤ ∑ _i : Position q, ∑ _j : Fin 3, m^2 := by
      apply Finset.sum_le_sum
      intro i _
      apply Finset.sum_le_sum
      intro j _
      exact Nat.pow_le_pow_left ((natAbs_le_boxRadius _ _).trans (h i)) _
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,mul_assoc]

theorem Legal.store_small (h : Legal m x) (hl : limit m q ≤ 2^k)
    (r : Reel m) (hz : Small k z) : Small k (store x r z) := by
  unfold limit at hl
  rintro (⟨i,j⟩|⟨i,b⟩|a)
  · exact ((natAbs_le_boxRadius _ _).trans (h i)).trans (by omega)
  · cases b <;> simp only [store,Bool.false_eq_true,ite_false,ite_true,Int.natAbs_natCast]
    · exact (r i.val).1.isLt.le.trans (by omega)
    · exact (r i.val).2.isLt.le.trans (by omega)
  · exact hz a

theorem Legal.save_small (h : Legal m x) (hl : limit m q ≤ 2^k)
    (i : Mark q) (hz : Small k z) :
    Small k (Function.update z i (quantity x:ℤ)) := by
  intro j
  by_cases he : j = i
  · subst j
    rw [Function.update_self,Int.natAbs_natCast]
    unfold limit at hl
    exact h.quantity_le.trans (by omega)
  · rw [Function.update_of_ne he]
    exact hz j

@[simp] theorem card_register (q : ℕ) :
    Fintype.card (Register q) = Fintype.card (Position q)*3 + (q*2 + (2*q+4)) := by
  simp only [Register,Fintype.card_sum,Fintype.card_prod,Mark,Fintype.card_fin,Fintype.card_bool]

end Walk
end CoulombDynamics.Leaf
