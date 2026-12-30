module

public import CoulombDynamics.Fermion.VectorBounds
public import CoulombDynamics.Execution.Gate

/-!
# Isometric basis encodings

Illegal codewords are orthogonal to the range of the encoding. Extension
by the identity on that complement gives a full reversible operator.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Fermion
open scoped ComplexConjugate Matrix.Norms.L2Operator

variable {α β γ : Type*}

def encode [DecidableEq β] (e : α ↪ β) : Matrix β α ℂ :=
  Matrix.of fun y x => if y = e x then 1 else 0

@[simp] theorem encode_apply [DecidableEq β] (e : α ↪ β) (y : β) (x : α) :
    encode e y x = if y = e x then 1 else 0 := rfl

section
variable [Fintype α] [Fintype β] [DecidableEq β]

omit [Fintype β] in
@[simp] theorem encode_on (e : α ↪ β) (ψ : α → ℂ) (x : α) :
    (encode e *ᵥ ψ) (e x) = ψ x := by
  classical
  simp [Matrix.mulVec, dotProduct, e.injective.eq_iff]

omit [Fintype β] in
theorem encode_off (e : α ↪ β) (ψ : α → ℂ) {y : β} (h : y ∉ Set.range e) :
    (encode e *ᵥ ψ) y = 0 := by
  have hn (x : α) : y ≠ e x := fun he => h ⟨x,he.symm⟩
  simp [Matrix.mulVec, dotProduct, hn]

omit [Fintype α] in
@[simp] theorem decode_apply (e : α ↪ β) (ψ : β → ℂ) (x : α) :
    ((encode e)ᴴ *ᵥ ψ) x = ψ (e x) := by
  simp [Matrix.mulVec, dotProduct]

theorem pair_encode (e : α ↪ β) (ψ φ : α → ℂ) :
    pair (encode e *ᵥ ψ) (encode e *ᵥ φ) = pair ψ φ := by
  let f (y : β) := conj ((encode e *ᵥ ψ) y) * (encode e *ᵥ φ) y
  have he : (∑ y ∈ Finset.univ.map e, f y) = ∑ y, f y := by
    refine Finset.sum_subset (Finset.subset_univ _) fun y _ hy => ?_
    have hn : y ∉ Set.range e := fun ⟨x,hx⟩ => hy (Finset.mem_map.mpr ⟨x,Finset.mem_univ _,hx⟩)
    unfold f
    rw [encode_off e φ hn, mul_zero]
  change (∑ y, f y) = _
  rw [← he, Finset.sum_map]
  simp only [f, encode_on, pair]

@[simp] theorem ampNorm_encode (e : α ↪ β) (ψ : α → ℂ) :
    ampNorm (encode e *ᵥ ψ) = ampNorm ψ := by
  apply (sq_eq_sq₀ (ampNorm_nonneg _) (ampNorm_nonneg _)).mp
  rw [ampNorm_sq, ampNorm_sq, mass, mass, pair_encode]

omit [Fintype α] in
@[simp] theorem encode_isometry [DecidableEq α] (e : α ↪ β) :
    (encode e)ᴴ * encode e = 1 := by
  ext x y
  simp [Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  simp only [eq_comm]

omit [Fintype α] in
theorem encode_trans [DecidableEq γ] (e : α ↪ β) (f : β ↪ γ) :
    encode (e.trans f) = encode f * encode e := by
  ext x y
  simp [Matrix.mul_apply]

/-- Extend a physical observable by zero on illegal basis states. -/
def encoded (e : α ↪ β) (A : Matrix α α ℂ) : Matrix β β ℂ :=
  encode e * A * (encode e)ᴴ

omit [Fintype β] in
theorem encoded_star (e : α ↪ β) (A : Matrix α α ℂ) :
    (encoded e A)ᴴ = encoded e Aᴴ := by
  simp [encoded, Matrix.mul_assoc]

variable [DecidableEq α]

theorem encoded_apply (e : α ↪ β) (A : Matrix α α ℂ) :
    encoded e A * encode e = encode e * A := by
  rw [encoded, Matrix.mul_assoc, encode_isometry, Matrix.mul_one]

theorem encoded_mul (e : α ↪ β) (A B : Matrix α α ℂ) :
    encoded e A * encoded e B = encoded e (A * B) := by
  change encoded e A * (encode e * B * (encode e)ᴴ) = _
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, encoded_apply, encoded,
    Matrix.mul_assoc (encode e) A B]

theorem encoded_mulVec (e : α ↪ β) (A : Matrix α α ℂ) (ψ : α → ℂ) :
    encoded e A *ᵥ (encode e *ᵥ ψ) = encode e *ᵥ (A *ᵥ ψ) := by
  rw [mulVec_mulVec, encoded_apply, ← mulVec_mulVec]

/-- Extend a reversible operation by identity on all illegal codes. -/
def complete (e : α ↪ β) (A : Matrix α α ℂ) : Matrix β β ℂ :=
  encoded e A + (1 - encoded e 1)

omit [Fintype β] in
@[simp] theorem complete_one (e : α ↪ β) : complete e 1 = 1 := by
  unfold complete
  abel

omit [Fintype β] in
theorem complete_star (e : α ↪ β) (A : Matrix α α ℂ) :
    (complete e A)ᴴ = complete e Aᴴ := by
  simp [complete, encoded_star]

theorem complete_mul (e : α ↪ β) (A B : Matrix α α ℂ) :
    complete e A * complete e B = complete e (A * B) := by
  simp only [complete, add_mul, mul_add, sub_mul, mul_sub, encoded_mul, mul_one, one_mul]
  abel

theorem complete_unitary (e : α ↪ β) {A : Matrix α α ℂ} (h : A ∈ unitaryGroup _ ℂ) :
    complete e A ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  change complete e A * (complete e A)ᴴ = 1
  rw [complete_star, complete_mul, show A * Aᴴ = 1 from h.2, complete_one]

theorem complete_apply (e : α ↪ β) (A : Matrix α α ℂ) :
    complete e A * encode e = encode e * A := by
  rw [complete, Matrix.add_mul, Matrix.sub_mul, encoded_apply, encoded_apply,
    Matrix.one_mul, Matrix.mul_one, sub_self, add_zero]

omit [Fintype β] in
theorem complete_off (e : α ↪ β) (A : Matrix α α ℂ) {x : β} (h : x ∉ Set.range e) (y : β) :
    complete e A y x = (1 : Matrix β β ℂ) y x := by
  have hn (i : α) : x ≠ e i := fun he => h ⟨i,he.symm⟩
  simp [complete, encoded, Matrix.mul_apply, hn]

end
end CoulombDynamics.Execution
