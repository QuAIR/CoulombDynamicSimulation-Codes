module

public import CoulombDynamics.Partition.Columns

/-!
# Uncomputing a rectangular signal embedding
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {D X α β : Type} [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {p : Procedure D} {c : Program D} {e : α ↪ Bits D} {d : β ↪ Bits D}
  {A B : Matrix β α ℂ} {U : Matrix α α ℂ} {r s : ℝ} {v a b : ℕ}

def finish (p : Procedure D) (c : Program D) : Procedure D where
  Aux := p.Aux
  program := p.program ++ Program.inverse (Program.onWires Function.Embedding.inl c)

omit [Fintype D] in
theorem Fits.finish (hp : p.Fits v a) (hc : RunsIn c b) :
    (p.finish c).Fits (v + c.length) (a + b) :=
  ⟨hp.memory.trans (Nat.le_add_right _ _),by
    simp only [Procedure.finish,List.length_append,Program.length_inverse,Program.length_onWires]
    exact Nat.add_le_add_right hp.length _,hp.depth.serial ((hc.map _).inverse)⟩

theorem Idle.finish (hp : p.Idle) (hc : Sends c 0 0) : (p.finish c).Idle :=
  Sends.append hp (Sends.inverse (Sends.onWires _ hc rfl))

omit [DecidableEq α] [DecidableEq β] in
theorem close_gate (X : Type) [Fintype X] [DecidableEq X]
    (h : Program.eval c * encode e * U = encode d * A) :
    Program.eval (Program.onWires (Function.Embedding.inl (β := X)) c) *
      (encode (e.trans (pad D X)) * U) = encode (d.trans (pad D X)) * A := by
  rw [← extend_left,Program.eval_onWires,encode_trans,encode_trans,
    ← Matrix.mul_assoc,← Matrix.mul_assoc,place_encode,Matrix.mul_assoc,
    Matrix.mul_assoc,Matrix.mul_assoc,← Matrix.mul_assoc (Program.eval c),h]

theorem Maps.finish (hp : p.Maps e d A r) (h : Program.eval c * encode e * U = encode d * B)
    (hb : ‖A - B‖ ≤ s) : (p.finish c).Acts e U (r+s) := by
  let C := Program.onWires (Function.Embedding.inl (β := p.Aux)) c
  let E := encode (e.trans (pad D p.Aux))
  let V := encode (d.trans (pad D p.Aux))
  have he : Program.eval C * (E * U) = V * B := close_gate _ h
  change ‖Program.eval (p.program ++ Program.inverse C) * E - E * U‖ ≤ _
  rw [← norm_mul_isometry (Program.eval C) _ (Program.unitary C).1,Matrix.mul_sub,
    Program.eval_append,Program.eval_inverse,← Matrix.mul_assoc,← Matrix.mul_assoc,
    show Program.eval C * (Program.eval C)ᴴ = 1 from (Program.unitary C).2,
    Matrix.one_mul,he]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (V * A) _).trans (add_le_add hp ?_)
  rw [← Matrix.mul_sub,norm_mul_isometry V _ (encode_isometry _)]
  exact hb

end CoulombDynamics.Partition.Procedure
