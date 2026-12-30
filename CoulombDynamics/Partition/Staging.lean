module

public import CoulombDynamics.Execution.Basis
public import CoulombDynamics.Partition.Compression

/-!
# Reversible relabeling on both sides of a clean call

The table used to load a request also unloads every ideal output. The
proof compares states before undoing this table, avoiding any condition
on the garbage produced in an erroneous branch.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.CleanMap

open Matrix Execution
open scoped Matrix.Norms.L2Operator

variable {α W D : Type} [Fintype W] [DecidableEq W]

omit [DecidableEq W] in
theorem ket_injective : Function.Injective (ket (α := Bits W)) := by
  intro x y h
  have hs := congrFun h x
  rw [ket_apply,ket_apply,ite_eq_left rfl] at hs
  by_contra hn
  rw [ite_eq_right hn] at hs
  exact one_ne_zero hs

def image (e : α ↪ Bits W) {p : Program W} {y : α → Bits W}
    (h : ∀ x, Sends p (e x) (y x)) : α ↪ Bits W where
  toFun := y
  inj' := by
    intro i j hij
    have hi := (h i).inverse
    rw [hij] at hi
    apply e.injective
    apply ket_injective
    exact (Eq.symm hi).trans (h j).inverse

variable [Fintype α] [DecidableEq α] {e d : α ↪ Bits W} {p q : Program W}
  {A : Matrix α α ℂ} {ε : ℝ}

theorem exact_eval (h : ∀ x, Sends p (e x) (d x)) : Program.eval p * encode e = encode d := by
  apply on_basis
  intro x
  rw [← mulVec_mulVec,encode_ket,encode_ket]
  exact h x

theorem surround (h : ∀ x, Sends p (e x) (d x)) :
    ‖Program.eval (p ++ q ++ Program.inverse p) * encode e - encode e * A‖ =
      ‖Program.eval q * encode d - encode d * A‖ := by
  rw [← norm_mul_isometry (Program.eval p) _ (Program.unitary p).1,
    Program.eval_append,Program.eval_append,Program.eval_inverse,Matrix.mul_sub,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,
    show Program.eval p * (Program.eval p)ᴴ = 1 from (Program.unitary p).2,
    Matrix.one_mul,Matrix.mul_assoc,exact_eval h,← Matrix.mul_assoc,exact_eval h]

theorem staged (h : ∀ x, Sends p (e x) (d x))
    (hq : ‖Program.eval q * encode d - encode d * A‖ ≤ ε) :
    ‖Program.eval (p ++ q ++ Program.inverse p) * encode e - encode e * A‖ ≤ ε := by
  rw [surround h]
  exact hq

theorem identity_on (h : ∀ x, Sends p (e x) (e x)) :
    ‖Program.eval p * encode e - encode e * (1 : Matrix α α ℂ)‖ = 0 := by
  rw [exact_eval h,Matrix.mul_one,sub_self,norm_zero]

variable [Fintype D] [DecidableEq D]

theorem idle (f : D ↪ W) (d : α ↪ Bits W) (c : Bits D) (hv : ∀ x, d x ∘ f = c)
    {p : Program D} (hp : Sends p c c) :
    ‖Program.eval (Program.onWires f p) * encode d - encode d * (1 : Matrix α α ℂ)‖ = 0 := by
  apply identity_on
  intro x
  exact Sends.onWires f (by rw [hv]; exact hp) rfl

end CoulombDynamics.Partition.CleanMap
