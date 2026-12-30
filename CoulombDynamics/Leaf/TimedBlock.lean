module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Clock

/-!
# Projecting a call onto the requested clock word

The clock input is fixed afresh in each query. Compression of the
time-aware signal block gives the desired reducing identities even
if arbitrary unprojected branches disturb the copied clock.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace

theorem Reduces.slice {ι κ ν : Type*} [Fintype ι] [Fintype κ] [Fintype ν]
    [DecidableEq κ] [DecidableEq ν] {e : ι ↪ κ} {j : κ ↪ ν}
    {X : Matrix ν ν ℂ} {Y : Matrix ι ι ℂ} (h : Reduces (encode (e.trans j)) X Y) :
    Reduces (encode e) ((encode j)ᴴ * X * encode j) Y := by
  rw [encode_trans] at h
  constructor
  · rw [Matrix.mul_assoc _ (encode j), Matrix.mul_assoc, h.right,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc, encode_isometry, Matrix.one_mul]
  · have hl := h.left
    rw [Matrix.conjTranspose_mul] at hl
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hl, Matrix.mul_assoc, Matrix.mul_assoc,
      encode_isometry, Matrix.mul_one]

namespace Query

variable {ι D W A : Type} {α : Type*} [Fintype ι] [DecidableEq ι]
  [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A]
  [Fintype W] [Address W] [DecidableEq W] [Fintype α] [DecidableEq α] {b : ℕ}

def stamp (D : Type) (t : Workspace.Word b) : Bits D ↪ Bits (D ⊕ Fin b) where
  toFun x := Sum.elim x t
  inj' := fun _ _ h => funext fun i => congrFun h (.inl i)

def attach (p : Code ((D ⊕ Fin b) ⊕ A)) : Code (Cell D A b) :=
  Code.onWires (Equiv.sumAssoc D (Fin b) A).toEmbedding p

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
@[simp] theorem length_attach (p : Code ((D ⊕ Fin b) ⊕ A)) :
    (attach p).length = p.length := Code.length_onWires _ _

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] in
theorem shift_stamp (t : Workspace.Word b) (x : Bits D) :
    shift D A t ((splitBits D (Fin b ⊕ A)).symm (x,0)) ∘ Equiv.sumAssoc D (Fin b) A =
      Sum.elim (stamp D t x) 0 := by
  funext j
  rcases j with (d|i)|a
  · rfl
  · exact zero_add _
  · rfl

theorem block_attach (p : Code ((D ⊕ Fin b) ⊕ A)) (i : ℕ) :
    block 0 (call (attach p) i) = (encode (stamp D (digits b i)))ᴴ *
      block 0 (asCall p) * encode (stamp D (digits b i)) := by
  ext x y
  rw [block_apply, call, Matrix.submatrix_apply, atWord, Matrix.submatrix_apply,
    attach, onEquiv, shift_stamp, shift_stamp]
  simp [Matrix.mul_apply, asCall_apply]

def addressed (p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A)) : Code (Cell D (A ⊕ W) b) :=
  attach (wrap p)

omit [Fintype D] [DecidableEq D] [Fintype A] [DecidableEq A] [DecidableEq W] in
@[simp] theorem length_addressed (p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A)) :
    (addressed p).length = p.length + 2 * Fintype.card W := by simp [addressed]

theorem reduces_addressed {e : ι ↪ Bits D} {c : Bits W ≃ α} {K : Channel ι α}
    {p : Code (((D ⊕ Fin b) ⊕ W) ⊕ A)} {i : ℕ}
    (h : Action (e.trans (stamp D (digits b i))) c K p) :
    Reduces (encode e) (block 0 (call (addressed p) i)) K.matrix := by
  rw [addressed, block_attach]
  exact h.reduces.slice

end Query
end CoulombDynamics.Leaf
