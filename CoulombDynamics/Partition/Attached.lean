module

public import CoulombDynamics.Partition.WallSelector
public import CoulombDynamics.Execution.Registers

/-!
# Adding an encoded signal on disjoint wires

The column index of the data map is unchanged. The signal factor can be
an arbitrary vector, allowing both sparse unary preparations and dense
Hadamard preparations to use the same tensor identity.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Register

open Matrix Execution
open scoped Matrix.Norms.L2Operator Classical

variable {U V α β ι : Type}

def pair (e : α ↪ Bits U) (f : β ↪ Bits V) : α × β ↪ Bits (U ⊕ V) :=
  (e.prodMap f).trans (splitBits U V).symm.toEmbedding

theorem pair_apply (e : α ↪ Bits U) (f : β ↪ Bits V) (x : α) (y : β) :
    pair e f (x,y) = Sum.elim (e x) (f y) := rfl

theorem pair_iff (e : α ↪ Bits U) (f : β ↪ Bits V) (z : Bits (U ⊕ V)) (x : α) (y : β) :
    z = pair e f (x,y) ↔ z ∘ Sum.inl = e x ∧ z ∘ Sum.inr = f y := by
  rw [← (splitBits U V).injective.eq_iff]
  change (z ∘ Sum.inl, z ∘ Sum.inr) = (e x, f y) ↔ _
  rw [Prod.mk.injEq]

def attach (A : Matrix (Bits U) ι ℂ) (v : Bits V → ℂ) : Matrix (Bits (U ⊕ V)) ι ℂ :=
  Matrix.of fun x i => A (x ∘ Sum.inl) i * v (x ∘ Sum.inr)

theorem attach_apply (A : Matrix (Bits U) ι ℂ) (v : Bits V → ℂ) (x : Bits (U ⊕ V)) (i : ι) :
    attach A v x i = A (x ∘ Sum.inl) i * v (x ∘ Sum.inr) := rfl

variable [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem tensor_attach (P : Operator U) (Q : Operator V) (A : Matrix (Bits U) ι ℂ)
    (v : Bits V → ℂ) :
    Execution.tensor P Q * attach A v = attach (P * A) (Q *ᵥ v) := by
  ext x i
  rw [Matrix.mul_apply, ← Equiv.sum_comp (splitBits U V).symm, Fintype.sum_prod_type,
    attach_apply, Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change P (x ∘ Sum.inl) y * Q (x ∘ Sum.inr) z * (A y i * v z) = _
  ring

omit [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem encode_pad (e : ι ↪ Bits U) (V : Type) [Fintype V] :
    encode (e.trans (pad U V)) = attach (encode e) (ket (0 : Bits V)) := by
  ext x i
  have hx : x = e.trans (pad U V) i ↔ x ∘ Sum.inl = e i ∧ x ∘ Sum.inr = 0 := by
    rw [← (splitBits U V).injective.eq_iff]
    change (x ∘ Sum.inl, x ∘ Sum.inr) = (e i, (0 : Bits V)) ↔ _
    rw [Prod.mk.injEq]
  simp only [encode_apply, attach_apply, ket_apply, hx]
  split_ifs <;> simp_all

variable [Fintype α] [Fintype β]

omit [DecidableEq U] [DecidableEq V] in
theorem encode_stack (e : α ↪ Bits U) (f : β ↪ Bits V)
    (A : Matrix α ι ℂ) (v : β → ℂ) :
    encode (pair e f) * stack (fun j => v j • A) =
      attach (encode e * A) (encode f *ᵥ v) := by
  ext x i
  rw [Matrix.mul_apply, Fintype.sum_prod_type, attach_apply, Matrix.mul_apply,
    Matrix.mulVec, dotProduct, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [encode_apply, pair_iff, stack, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp_all [mul_comm]

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] [Fintype β] in
theorem encode_vector [DecidableEq β] (f : α ↪ β) (v : α → ℂ) :
    encode f *ᵥ v = ∑ a, v a • ket (f a) := by
  funext x
  simp [mulVec, dotProduct, Finset.sum_apply, ket_apply, mul_ite, ite_mul]

end CoulombDynamics.Partition.Register
