module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Exact

/-!
# Transferring clean error through a circuit

Embedding and renaming work registers preserves the clean error estimate,
including when the physical space has additional illegal codewords.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution Function.Embedding

namespace Exact

variable {ι κ D W A : Type}
  [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  [Fintype D] [DecidableEq D] [Fintype W] [Address W] [DecidableEq W] [Fintype A] [Address A] [DecidableEq A]
  {f : κ ↪ Bits (D ⊕ W)} {M : Matrix κ κ ℂ} {U : Matrix ι ι ℂ}
  {w : ℕ} {ε : ℝ}

omit [Address W] in
theorem clean (R : Exact f M) (u : ι ↪ κ)
    (h : ‖M * encode u - encode u * U‖ ≤ ε) :
    Clean ((u.trans f).trans (pad _ R.Work)) (fun _ => True) (Code.compile R.code) U ε := by
  apply Clean.of_operator
  let j := f.trans (pad _ R.Work)
  change ‖Code.eval R.code * encode (u.trans j) - encode (u.trans j) * U‖ ≤ ε
  rw [encode_trans, ← Matrix.mul_assoc, R.correct, Matrix.mul_assoc, Matrix.mul_assoc,
    ← Matrix.mul_sub]
  exact (Matrix.l2_opNorm_mul _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) (norm_embedding _)).trans h)

def link (D W A : Type) [Fintype W] [Address W] [Fintype A] [Address A]
    (h : Fintype.card W + Fintype.card A ≤ w) : ((D ⊕ W) ⊕ A) ↪ D ⊕ Fin w :=
  let i := (Address.number (W ⊕ A)).toEmbedding.trans
    (Fin.castLEEmb (by rw [Fintype.card_sum]; exact h))
  (Equiv.sumAssoc D W A).toEmbedding.trans (spread D i)

omit [Fintype D] [DecidableEq D] [Fintype ι] [DecidableEq ι]
  [DecidableEq W] [DecidableEq A] in
theorem link_pad (e : ι ↪ Bits D) (h : Fintype.card W + Fintype.card A ≤ w) :
    ((e.trans (pad D W)).trans (pad _ A)).trans (extendBits (link D W A h)) =
      e.trans (pad _ (Fin w)) := by
  apply Function.Embedding.ext
  intro x
  apply bits_ext (link D W A h)
  · rw [Function.Embedding.trans_apply, extendBits_comp]
    funext i
    rcases i with (d|u)|a <;> rfl
  · rw [Function.Embedding.trans_apply, rest_extendBits]
    funext i
    obtain ⟨d,hn⟩ := i
    rcases d with d|j
    · exact False.elim (hn ⟨.inl (.inl d),rfl⟩)
    · rfl

def codeOn (R : Exact f M) (hw : Fintype.card W + R.width ≤ w) : Code (D ⊕ Fin w) :=
  Code.onWires (link D W R.Work hw) R.code

@[simp] theorem length_codeOn (R : Exact f M) (hw : Fintype.card W + R.width ≤ w) :
    (R.codeOn hw).length = R.gates := Code.length_onWires _ _

theorem codeOn_clean (R : Exact f M) (hw : Fintype.card W + R.width ≤ w)
    (u : ι ↪ κ) (e : ι ↪ Bits D) (he : u.trans f = e.trans (pad _ W))
    (h : ‖M * encode u - encode u * U‖ ≤ ε) :
    Clean (e.trans (pad _ (Fin w))) (fun _ => True) (Code.compile (R.codeOn hw)) U ε := by
  have hc := (R.clean u h).onWires (link D W R.Work hw)
  erw [he,link_pad] at hc
  rwa [codeOn,Code.compile_onWires]

end Exact
end CoulombDynamics.Leaf
