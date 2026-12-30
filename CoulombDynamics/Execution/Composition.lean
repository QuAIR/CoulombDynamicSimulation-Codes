module

public import CoulombDynamics.Execution.Locality
public import Mathlib.Data.Finset.Sum

/-!
# Tensor products and schedules

A parallel schedule is available only for programs with disjoint physical
supports. Flattening the schedule preserves the very same list of gates.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Function.Embedding
open scoped Kronecker Classical

variable {U V W : Type}

abbrev splitBits (U V : Type) : Bits (U ⊕ V) ≃ Bits U × Bits V :=
  Equiv.sumArrowEquivProdArrow U V Bit

def tensor (A : Operator U) (B : Operator V) : Operator (U ⊕ V) :=
  (A ⊗ₖ B).submatrix (splitBits U V) (splitBits U V)

theorem tensor_apply (A : Operator U) (B : Operator V) (x y : Bits (U ⊕ V)) :
    tensor A B x y = A (x ∘ Sum.inl) (y ∘ Sum.inl) * B (x ∘ Sum.inr) (y ∘ Sum.inr) := rfl

theorem rest_left (x y : Bits (U ⊕ V)) :
    rest inl x = rest inl y ↔ x ∘ Sum.inr = y ∘ Sum.inr := by
  rw [rest_eq_iff]
  constructor
  · exact fun h => funext fun j => h (.inr j) (by rintro ⟨i,⟨⟩⟩)
  · rintro h (i|j) hi
    · exact False.elim (hi ⟨i,rfl⟩)
    · exact congrFun h j

theorem rest_right (x y : Bits (U ⊕ V)) :
    rest inr x = rest inr y ↔ x ∘ Sum.inl = y ∘ Sum.inl := by
  rw [rest_eq_iff]
  constructor
  · exact fun h => funext fun i => h (.inl i) (by rintro ⟨j,⟨⟩⟩)
  · rintro h (i|j) hi
    · exact congrFun h i
    · exact False.elim (hi ⟨j,rfl⟩)

theorem place_left [Fintype V] (A : Operator U) :
    (place inl A : Operator (U ⊕ V)) = tensor A 1 := by
  ext x y
  simp only [place_apply, tensor_apply, Matrix.one_apply, rest_left]
  rfl

theorem place_right [Fintype U] (B : Operator V) :
    (place inr B : Operator (U ⊕ V)) = tensor 1 B := by
  ext x y
  simp only [place_apply, tensor_apply, Matrix.one_apply, rest_right]
  rw [mul_comm]
  rfl

theorem tensor_mul [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (A C : Operator U) (B D : Operator V) :
    tensor A B * tensor C D = tensor (A * C) (B * D) := by
  rw [tensor, tensor, tensor, submatrix_mul_equiv, ← mul_kronecker_mul]

namespace Program

def parallel (p : Program U) (q : Program V) : Program (U ⊕ V) :=
  onWires inl p ++ onWires inr q

@[simp] theorem length_parallel (p : Program U) (q : Program V) :
    (parallel p q).length = p.length + q.length := by simp [parallel]

@[simp] theorem eval_parallel [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    (p : Program U) (q : Program V) :
    eval (parallel p q) = tensor (eval p) (eval q) := by
  rw [parallel, eval_append, eval_onWires, eval_onWires, place_left, place_right, tensor_mul,
    one_mul, mul_one]

end Program

inductive RunsIn {W : Type} [DecidableEq W] : Program W → ℕ → Prop where
  | empty : RunsIn [] 0
  | single (a : Gate W) : RunsIn [a] 1
  | serial {p q : Program W} {d f : ℕ} (hp : RunsIn p d) (hq : RunsIn q f) :
      RunsIn (p ++ q) (d + f)
  | parallel {p q : Program W} {d f : ℕ} (hp : RunsIn p d) (hq : RunsIn q f)
      (h : Disjoint (Program.support p) (Program.support q)) : RunsIn (p ++ q) (max d f)
  | weaken {p : Program W} {d f : ℕ} (hp : RunsIn p d) (h : d ≤ f) : RunsIn p f

namespace RunsIn

open Program

variable [DecidableEq W] {p : Program W} {d : ℕ}

theorem sequential (p : Program W) : RunsIn p p.length := by
  induction p with
  | nil => exact empty
  | cons a p ih =>
    simpa only [List.singleton_append, List.length_cons, Nat.add_comm 1] using
      (single a).serial ih

theorem map [DecidableEq V] (hp : RunsIn p d) (e : W ↪ V) : RunsIn (onWires e p) d := by
  induction hp with
  | empty => exact empty
  | single a => exact single _
  | serial _ _ ih jh => rw [onWires_append]; exact ih.serial jh
  | parallel _ _ h ih jh =>
    rw [onWires_append]
    exact ih.parallel jh (by rw [support_onWires, support_onWires, Finset.disjoint_map]; exact h)
  | weaken _ h ih => exact ih.weaken h

theorem inverse (hp : RunsIn p d) : RunsIn (Program.inverse p) d := by
  have rev (p q : Program W) :
      Program.inverse (p ++ q) = Program.inverse q ++ Program.inverse p := by simp [Program.inverse]
  induction hp with
  | empty => exact empty
  | single a => exact single _
  | serial _ _ ih jh => rw [rev, Nat.add_comm]; exact jh.serial ih
  | parallel _ _ h ih jh =>
    rw [rev, max_comm]
    exact jh.parallel ih (by rw [support_inverse, support_inverse]; exact h.symm)
  | weaken _ h ih => exact ih.weaken h

theorem tensor [DecidableEq V] {q : Program V} {f : ℕ}
    (hp : RunsIn p d) (hq : RunsIn q f) : RunsIn (Program.parallel p q) (max d f) := by
  apply (hp.map inl).parallel (hq.map inr)
  rw [support_onWires, support_onWires]
  exact Finset.disjoint_map_inl_map_inr _ _

end RunsIn
end CoulombDynamics.Execution
