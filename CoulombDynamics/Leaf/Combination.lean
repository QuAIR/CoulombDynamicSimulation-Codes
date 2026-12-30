module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Hadamard
public import CoulombDynamics.Leaf.Counter

/-!
# Uniform block combinations on physical wires

The proof expands both preparation labels. Equal input and output labels
give an ordinary controlled average. The two-label formula also applies to
bidirectionally prepared paths with different enumeration addresses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution
open scoped ComplexConjugate

variable {ι α β : Type*} {D W : Type}

def average [Fintype α] {M : Type*} [AddCommMonoid M] [Module ℝ M] (f : α → M) : M :=
  (Fintype.card α : ℝ)⁻¹ • ∑ a, f a

section
variable {M : Type*} [AddCommMonoid M] [Module ℝ M] [Fintype α] [Fintype β]

theorem average_equiv (e : α ≃ β) (f : β → M) : average (fun a => f (e a)) = average f := by
  rw [average, average, Fintype.card_congr e, Equiv.sum_comp e]

theorem average_prod (f : α × β → M) :
    average f = average fun a => average fun b => f (a,b) := by
  simp only [average, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type, ← Finset.smul_sum,
    smul_smul, _root_.mul_inv_rev]
  rw [mul_comm]

theorem average_smul (r : ℝ) (f : α → M) :
    average (fun a => r • f a) = r • average f := by
  rw [average, average, ← Finset.smul_sum, smul_comm]

theorem average_const [Nonempty α] (v : M) : average (fun _ : α => v) = v := by
  rw [average, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    inv_smul_smul₀ (by positivity)]

@[simp] theorem average_zero : average (fun _ : α => (0 : M)) = 0 := by simp [average]

theorem average_congr {f g : α → M} (h : ∀ i, f i = g i) : average f = average g :=
  congrArg average (funext h)

end

@[simp] theorem average_apply [Fintype α] (f : α → Matrix ι β ℂ) (i : ι) (j : β) :
    average f i j = average (fun a => f a i j) := by
  simp [average, Matrix.sum_apply]

theorem compression_apply [Fintype β] [DecidableEq β] (e : ι ↪ β) (V : Matrix β β ℂ)
    (i j : ι) : ((encode e)ᴴ * V * encode e) i j = V (e i) (e j) := by
  simp [Matrix.mul_apply]

def prepare (D W : Type) [Fintype W] [Address W] : Code (D ⊕ W) :=
  Code.onWires Function.Embedding.inr (hadamardAll W)

def sandwich [Fintype W] [Address W] (p : Code (D ⊕ W)) : Code (D ⊕ W) :=
  prepare D W ++ p ++ Code.inverse (prepare D W)

@[simp] theorem sandwich_length [Fintype W] [Address W] (p : Code (D ⊕ W)) :
    (sandwich p).length = Fintype.card W + p.length + Fintype.card W := by
  simp [sandwich, prepare, Nat.add_assoc]

variable [Fintype W] [Address W] [DecidableEq W] [Fintype D] [DecidableEq D]

def flatAmplitude (W : Type) [Fintype W] [DecidableEq W] : ℂ :=
  ((Real.sqrt (Fintype.card (Bits W) : ℝ) : ℝ) : ℂ)⁻¹

@[simp] theorem flatAmplitude_real (W : Type) [Fintype W] [DecidableEq W] :
    conj (flatAmplitude W) = flatAmplitude W := by simp [flatAmplitude]

theorem flatAmplitude_sq (W : Type) [Fintype W] [DecidableEq W] :
    flatAmplitude W * flatAmplitude W = (↑((Fintype.card (Bits W) : ℝ)⁻¹) : ℂ) := by
  rw [← sq, flatAmplitude, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by positivity),
    Complex.ofReal_inv]

theorem prepare_entry (x y : Bits D) (z : Bits W) :
    Code.eval (prepare D W) (Sum.elim x z) (Sum.elim y 0) =
      if x = y then flatAmplitude W else 0 := by
  rw [prepare, Code.eval_onWires, place_right, tensor_apply]
  change (1 : Operator D) x y * Code.eval (hadamardAll W) z 0 = _
  rw [Matrix.one_apply, hadamardAll_zero, ite_mul, one_mul, zero_mul]
  rfl

omit [Address W] in
theorem sum_pair {A : Type*} [AddCommMonoid A] (f : Bits (D ⊕ W) → A) :
    ∑ x, f x = ∑ x : Bits D, ∑ z : Bits W, f (Sum.elim x z) := by
  rw [← Equiv.sum_comp (splitBits D W).symm, Fintype.sum_prod_type]
  rfl

theorem prepare_mul (V : Operator (D ⊕ W)) (x : Bits D) (y : Bits (D ⊕ W)) :
    ((Code.eval (prepare D W))ᴴ * V) (Sum.elim x 0) y =
      flatAmplitude W * ∑ a : Bits W, V (Sum.elim x a) y := by
  rw [Matrix.mul_apply, sum_pair]
  simp only [conjTranspose_apply, prepare_entry, star_ite, Complex.star_def,
    flatAmplitude_real, map_zero, ite_mul, zero_mul]
  simp [← Finset.mul_sum]

theorem mul_prepare (V : Operator (D ⊕ W)) (x : Bits (D ⊕ W)) (y : Bits D) :
    (V * Code.eval (prepare D W)) x (Sum.elim y 0) =
      (∑ a : Bits W, V x (Sum.elim y a)) * flatAmplitude W := by
  rw [Matrix.mul_apply, sum_pair]
  simp only [prepare_entry, mul_ite, mul_zero]
  simp [← Finset.sum_mul]

theorem sandwich_apply (p : Code (D ⊕ W)) (x y : Bits D) :
    Code.eval (sandwich p) (Sum.elim x 0) (Sum.elim y 0) =
      average fun a : Bits W => ∑ b : Bits W, Code.eval p (Sum.elim x a) (Sum.elim y b) := by
  rw [sandwich, Code.eval_append, Code.eval_append, Code.eval_inverse, prepare_mul]
  simp_rw [mul_prepare]
  rw [← Finset.sum_mul, average, Complex.real_smul, ← flatAmplitude_sq]
  ring

/-- The control need only be preserved on the projected block. -/
theorem sandwich_block (e : ι ↪ Bits D) (p : Code (D ⊕ W)) (f : Bits W → Matrix ι ι ℂ)
    (h : ∀ x y a b, Code.eval p (Sum.elim (e x) a) (Sum.elim (e y) b) =
      if a = b then f a x y else 0) :
    (encode (e.trans (pad D W)))ᴴ * Code.eval (sandwich p) * encode (e.trans (pad D W)) =
      average f := by
  ext x y
  rw [compression_apply, average_apply]
  change Code.eval (sandwich p) (Sum.elim (e x) 0) (Sum.elim (e y) 0) = _
  rw [sandwich_apply]
  simp only [h, Finset.sum_ite_eq, Finset.mem_univ, ite_true]

end CoulombDynamics.Leaf
