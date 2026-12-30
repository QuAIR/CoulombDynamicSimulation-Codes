module

public import CoulombDynamics.Execution.Pulse
public import Mathlib.Data.Matrix.Block

/-!
# Elementary implementation of a pulse and a controlled pulse

The first local coordinate is always the target. A control can be active
on either bit value, and must be a different physical wire.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix

variable {W : Type}

theorem unitary_restrict {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (e : α ≃ β) {M : Matrix β β ℂ} (h : M ∈ unitaryGroup _ ℂ) :
    M.submatrix e e ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  change M.submatrix e e * (M.submatrix e e)ᴴ = 1
  rw [conjTranspose_submatrix, submatrix_mul_equiv, show M * Mᴴ = 1 from h.2,
    submatrix_one_equiv]

theorem unitary_blocks {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (M : β → Matrix α α ℂ) (h : ∀ b, M b ∈ unitaryGroup _ ℂ) :
    blockDiagonal M ∈ unitaryGroup _ ℂ := by
  rw [mem_unitaryGroup_iff]
  change blockDiagonal M * (blockDiagonal M)ᴴ = 1
  rw [blockDiagonal_conjTranspose, ← blockDiagonal_mul,
    show (fun b => M b * (M b)ᴴ) = 1 from funext fun b => (h b).2, blockDiagonal_one]

theorem apply_block {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]
    (M : β → Matrix α α ℂ) (v : α × β → ℂ) (x : α) (y : β) :
    (blockDiagonal M *ᵥ v) (x,y) = (M y *ᵥ fun a => v (a,y)) x := by
  simp [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, blockDiagonal_apply']

def unaryToken (a : Pulse) : Token where
  width := 1
  legal := .inl rfl
  matrix := a.matrix.submatrix (Equiv.funUnique (Fin 1) Bit) (Equiv.funUnique (Fin 1) Bit)
  unitary := unitary_restrict _ a.unitary

def whenBit (b : Bit) (A : QubitOp) (i : Bit) : QubitOp := if i = b then A else 1

def binaryToken (b : Bit) (a : Pulse) : Token where
  width := 2
  legal := .inr rfl
  matrix := (blockDiagonal (whenBit b a.matrix)).submatrix
    (finTwoArrowEquiv Bit) (finTwoArrowEquiv Bit)
  unitary := by
    apply unitary_restrict
    refine unitary_blocks _ fun i => ?_
    unfold whenBit
    split
    · exact a.unitary
    · exact (unitaryGroup _ ℂ).one_mem

def oneWire (t : W) : Fin 1 ↪ W := ⟨fun _ => t, fun _ _ _ => Subsingleton.elim _ _⟩

def twoWires (t c : W) (h : t ≠ c) : Fin 2 ↪ W where
  toFun i := if i = 0 then t else c
  inj' := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all

@[simp] theorem twoWires_zero (t c : W) (h : t ≠ c) : twoWires t c h 0 = t := rfl
@[simp] theorem twoWires_one (t c : W) (h : t ≠ c) : twoWires t c h 1 = c := rfl

def unary (t : W) (a : Pulse) : Gate W := ⟨unaryToken a, oneWire t⟩

def binary (t c : W) (h : t ≠ c) (b : Bit) (a : Pulse) : Gate W :=
  ⟨binaryToken b a, twoWires t c h⟩

def line [DecidableEq W] (t : W) (x : Bits W) (ψ : Bits W → ℂ) : Bit → ℂ :=
  fun i => ψ (Function.update x t i)

variable [DecidableEq W]

theorem overwrite_one (t : W) (x : Bits W) (i : Bit) :
    overwrite (oneWire t) (fun _ => i) x = Function.update x t i := by
  funext k
  by_cases h : k = t
  · subst k
    rw [Function.update_self]
    exact overwrite_inside (oneWire t) _ _ 0
  · rw [overwrite_outside, Function.update_of_ne h]
    exact fun ⟨_,he⟩ => h he.symm

theorem overwrite_two (t c : W) (h : t ≠ c) (x : Bits W) (i : Bit) :
    overwrite (twoWires t c h) ((finTwoArrowEquiv Bit).symm (i,x c)) x =
      Function.update x t i := by
  apply bits_ext (twoWires t c h)
  · rw [overwrite_comp]
    funext k
    fin_cases k
    · change i = Function.update x t i t
      rw [Function.update_self]
    · change x c = Function.update x t i c
      rw [Function.update_of_ne h.symm]
  · rw [rest_overwrite, rest_eq_iff]
    intro j hj
    exact (Function.update_of_ne (fun h' => hj ⟨0,h'.symm⟩) _ _).symm

@[simp] theorem line_update (t : W) (x : Bits W) (ψ : Bits W → ℂ) (i : Bit) :
    line t (Function.update x t i) ψ = line t x ψ := by
  funext j
  simp [line]

variable [Fintype W]

theorem unary_mulVec (t : W) (a : Pulse) (ψ : Bits W → ℂ) (x : Bits W) :
    ((unary t a).eval *ᵥ ψ) x = (a.matrix *ᵥ line t x ψ) (x t) := by
  change (place (oneWire t) (unaryToken a).matrix *ᵥ ψ) x = _
  unfold unaryToken
  dsimp only
  rw [place_mulVec]
  change (∑ y : Bits (Fin 1), a.matrix (x t) (y 0) * ψ (overwrite (oneWire t) y x)) = _
  rw [← Equiv.sum_comp (Equiv.funUnique (Fin 1) Bit).symm]
  change (∑ i : Bit, a.matrix (x t) i * ψ (overwrite (oneWire t) (fun _ => i) x)) = _
  simp_rw [overwrite_one]
  rfl

theorem binary_mulVec (t c : W) (h : t ≠ c) (b : Bit) (a : Pulse)
    (ψ : Bits W → ℂ) (x : Bits W) :
    ((binary t c h b a).eval *ᵥ ψ) x =
      (whenBit b a.matrix (x c) *ᵥ line t x ψ) (x t) := by
  change (place (twoWires t c h) (binaryToken b a).matrix *ᵥ ψ) x = _
  unfold binaryToken
  dsimp only
  rw [place_mulVec]
  change ((blockDiagonal (whenBit b a.matrix)).submatrix
    (finTwoArrowEquiv Bit) (finTwoArrowEquiv Bit) *ᵥ
      (fun y => ψ (overwrite (twoWires t c h) y x))) (x ∘ twoWires t c h) = _
  rw [submatrix_mulVec_equiv]
  change (blockDiagonal (whenBit b a.matrix) *ᵥ _) (x t,x c) = _
  rw [apply_block]
  simp only [Function.comp_apply, overwrite_two]
  rfl

theorem line_unary (t : W) (a : Pulse) (ψ : Bits W → ℂ) (x : Bits W) :
    line t x ((unary t a).eval *ᵥ ψ) = a.matrix *ᵥ line t x ψ := by
  funext i
  simp [line, unary_mulVec]

theorem line_binary (t c : W) (h : t ≠ c) (b : Bit) (a : Pulse)
    (ψ : Bits W → ℂ) (x : Bits W) :
    line t x ((binary t c h b a).eval *ᵥ ψ) = whenBit b a.matrix (x c) *ᵥ line t x ψ := by
  funext i
  simp [line, binary_mulVec, h.symm]

end CoulombDynamics.Execution
