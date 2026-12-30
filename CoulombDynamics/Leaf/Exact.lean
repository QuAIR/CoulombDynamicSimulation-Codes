module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Compile
public import CoulombDynamics.Execution.Relabel
public import CoulombDynamics.Execution.Columns

/-!
# Composing exact transformations with clean auxiliary registers

Each realization has a concrete code and its own finite set of work
wires. Sequential composition allocates disjoint work and returns every
such wire to zero. The specified matrix is unrestricted on its data
index and can include a signal or a coherent selector register.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution Function.Embedding

structure Exact {ι : Type*} {D : Type} [Fintype ι] [DecidableEq ι]
    [Fintype D] [DecidableEq D] (e : ι ↪ Bits D) (M : Matrix ι ι ℂ) where
  Work : Type
  [finite : Fintype Work]
  [eq : DecidableEq Work]
  [address : Address Work]
  code : Code (D ⊕ Work)
  correct : Code.eval code * encode (e.trans (pad D Work)) = encode (e.trans (pad D Work)) * M

attribute [instance] Exact.finite Exact.eq Exact.address

namespace Exact

variable {ι : Type*} {D A S : Type} [Fintype ι] [DecidableEq ι]
  [Fintype D] [DecidableEq D] [Fintype A] [Address A] [DecidableEq A] [Fintype S] [DecidableEq S]
  {e : ι ↪ Bits D} {M N : Matrix ι ι ℂ}

def gates (R : Exact e M) := R.code.length
def width (R : Exact e M) := Fintype.card R.Work

def byColumns (p : Code (D ⊕ A))
    (h : ∀ x, Code.eval p *ᵥ ket (Sum.elim (e x) 0) =
      ∑ y, M y x • ket (Sum.elim (e y) 0)) : Exact e M where
  Work := A
  code := p
  correct := by
    ext z x
    have hv := congrFun (h x) z
    rw [mulVec_ket, Finset.sum_apply] at hv
    simp only [Matrix.mul_apply, encode_apply, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    apply hv.trans
    apply Finset.sum_congr rfl
    intro y _
    rw [Pi.smul_apply, ket_apply, smul_eq_mul, mul_comm]
    rfl

theorem column (R : Exact e M) (x : ι) :
    Code.eval R.code *ᵥ ket (Sum.elim (e x) 0) =
      ∑ y, M y x • ket (Sum.elim (e y) 0) := by
  let j := e.trans (pad D R.Work)
  change Code.eval R.code *ᵥ ket (j x) = ∑ y, M y x • ket (j y)
  rw [← encode_ket, mulVec_mulVec, R.correct, ← mulVec_mulVec, sum_column M x, Matrix.mulVec_sum]
  exact Finset.sum_congr rfl fun y _ => by rw [Matrix.mulVec_smul, encode_ket]

def spread (D : Type) (j : A ↪ S) : (D ⊕ A) ↪ D ⊕ S :=
  sumMap (Function.Embedding.refl D) j

omit [Fintype ι] [DecidableEq ι] [Fintype D] [DecidableEq D]
  [Fintype A] [Address A] [DecidableEq A] [Fintype S] [DecidableEq S] in
theorem spread_pad (j : A ↪ S) (e : ι ↪ Bits D) :
    (e.trans (pad D A)).trans (extendBits (spread D j)) = e.trans (pad D S) := by
  apply Function.Embedding.ext
  intro x
  apply bits_ext (spread D j)
  · rw [Function.Embedding.trans_apply, extendBits_comp]
    funext i
    cases i <;> rfl
  · rw [Function.Embedding.trans_apply, rest_extendBits]
    funext i
    obtain ⟨d,h⟩ := i
    rcases d with d|s
    · exact False.elim (h ⟨.inl d,rfl⟩)
    · rfl

theorem extend (R : Exact e M) (j : R.Work ↪ S) :
    Code.eval (Code.onWires (spread D j) R.code) * encode (e.trans (pad D S)) =
      encode (e.trans (pad D S)) * M := by
  rw [← spread_pad j e, encode_trans, Code.eval_onWires, ← Matrix.mul_assoc,
    place_encode, Matrix.mul_assoc, R.correct, Matrix.mul_assoc]

def mul (R : Exact e M) (Q : Exact e N) : Exact e (M*N) where
  Work := R.Work ⊕ Q.Work
  code := Code.onWires (spread D inr) Q.code ++ Code.onWires (spread D inl) R.code
  correct := by
    rw [Code.eval_append, Matrix.mul_assoc, Q.extend, ← Matrix.mul_assoc,
      R.extend, Matrix.mul_assoc]

@[simp] theorem gates_mul (R : Exact e M) (Q : Exact e N) : (R.mul Q).gates = R.gates + Q.gates := by
  simp [gates, mul, Nat.add_comm]

@[simp] theorem width_mul (R : Exact e M) (Q : Exact e N) : (R.mul Q).width = R.width + Q.width := by
  exact Fintype.card_sum

def adjoint (R : Exact e M) (hM : M * Mᴴ = 1) : Exact e Mᴴ where
  Work := R.Work
  code := Code.inverse R.code
  correct := by
    rw [Code.eval_inverse]
    calc
      _ = (Code.eval R.code)ᴴ * (encode (e.trans (pad D R.Work)) * (M * Mᴴ)) := by
        rw [hM, Matrix.mul_one]
      _ = _ := by
        rw [← Matrix.mul_assoc _ M, ← R.correct, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
          show (Code.eval R.code)ᴴ * Code.eval R.code = 1 from (Code.unitary _).1,
          Matrix.one_mul]

@[simp] theorem gates_adjoint (R : Exact e M) (hM : M*Mᴴ = 1) :
    (R.adjoint hM).gates = R.gates := Code.length_inverse _

@[simp] theorem width_adjoint (R : Exact e M) (hM : M*Mᴴ = 1) :
    (R.adjoint hM).width = R.width := rfl

def one (e : ι ↪ Bits D) : Exact e 1 where
  Work := Empty
  code := []
  correct := by simp

def cast (R : Exact e M) (h : M = N) : Exact e N :=
  ⟨R.Work, R.code, by rw [← h]; exact R.correct⟩

@[simp] theorem gates_cast (R : Exact e M) (h : M = N) : (R.cast h).gates = R.gates := rfl
@[simp] theorem width_cast (R : Exact e M) (h : M = N) : (R.cast h).width = R.width := rfl

end Exact
end CoulombDynamics.Leaf
