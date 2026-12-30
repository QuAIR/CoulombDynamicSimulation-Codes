module

public import CoulombDynamics.Partition.Procedure

/-!
# Rectangular clean estimates through serial gate lists
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Procedure

open Execution Matrix
open scoped Classical Matrix.Norms.L2Operator

variable {D X Y α β : Type} [Fintype D] [DecidableEq D]
  [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
  [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  {p q : Procedure D} {c : Program D} {e : α ↪ Bits D} {d : β ↪ Bits D}
  {A : Matrix β α ℂ} {B : Matrix β β ℂ} {r s : ℝ} {v a b : ℕ}

def Maps (p : Procedure D) (e : α ↪ Bits D) (d : β ↪ Bits D) (A : Matrix β α ℂ) (r : ℝ) :=
  ‖Program.eval p.program * encode (e.trans (pad D p.Aux)) -
    encode (d.trans (pad D p.Aux)) * A‖ ≤ r

omit [DecidableEq β] in
theorem Maps.onWires (hp : p.Maps e d A r) (j : p.Aux ↪ Y) :
    ‖Program.eval (Program.onWires (wires j) p.program) * encode (e.trans (pad D Y)) -
      encode (d.trans (pad D Y)) * A‖ ≤ r := by
  rw [← enlarge j e,← enlarge j d,Program.eval_onWires,
    encode_trans (e.trans _) _,encode_trans (d.trans _) _,
    ← Matrix.mul_assoc,place_encode,Matrix.mul_assoc,Matrix.mul_assoc,
    ← Matrix.mul_sub,norm_mul_isometry _ _ (encode_isometry _)]
  exact hp

theorem Maps.serial (hp : p.Maps e d A r) (hq : q.Acts d B s) (ha : Aᴴ * A = 1) :
    (p.serial q).Maps e d (B * A) (r+s) := by
  let U := Program.eval (Program.onWires (wires (Function.Embedding.inr (α := p.Aux))) q.program)
  let X := encode (d.trans (pad D (p.Aux ⊕ q.Aux)))
  have he := hp.onWires (Function.Embedding.inl (β := q.Aux))
  have hh := Maps.onWires (show q.Maps d d B s from hq) (Function.Embedding.inr (α := p.Aux))
  have hl : ‖U * (X * A) - X * (B * A)‖ ≤ s := restrict_clean_error _ _ _ _ ha hh
  unfold Maps Procedure.serial
  dsimp only
  rw [Program.eval_append, Matrix.mul_assoc]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (U * (X * A)) _).trans (add_le_add ?_ hl)
  exact replace_same _ _ _ (Program.unitary _).1 he

def quick (c : Program D) : Procedure D where
  Aux := Empty
  program := Program.onWires Function.Embedding.inl c

omit [Fintype D] in
theorem quick_fits (hc : RunsIn c a) (hl : c.length ≤ v) : (quick c).Fits v a :=
  ⟨by change Fintype.card Empty ≤ v; simp,by rw [quick,Program.length_onWires]; exact hl,hc.map _⟩

theorem quick_idle (hc : Sends c 0 0) : (quick c).Idle :=
  Sends.onWires _ hc rfl

omit [Fintype D] [DecidableEq D] [Fintype X] [DecidableEq X] in
theorem extend_left (D X : Type) : extendBits (Function.Embedding.inl : D ↪ D ⊕ X) = pad D X := by
  apply Function.Embedding.ext
  intro x
  apply bits_ext Function.Embedding.inl
  · rw [extendBits_comp]
    rfl
  rw [rest_extendBits]
  funext i
  obtain ⟨i|i,h⟩ := i
  · exact False.elim (h ⟨i,rfl⟩)
  rfl

omit [Fintype α] [DecidableEq α] [DecidableEq β] in
theorem pad_columns (X : Type) [Fintype X] [DecidableEq X]
    (h : Program.eval c * encode e = encode d * A) :
    Program.eval (Program.onWires (Function.Embedding.inl (β := X)) c) * encode (e.trans (pad D X)) =
      encode (d.trans (pad D X)) * A := by
  rw [← extend_left,Program.eval_onWires,encode_trans,encode_trans,← Matrix.mul_assoc,
    place_encode,Matrix.mul_assoc,h,Matrix.mul_assoc]

omit [DecidableEq β] in
theorem quick_maps (h : Program.eval c * encode e = encode d * A) : (quick c).Maps e d A 0 := by
  change ‖Program.eval (Program.onWires (Function.Embedding.inl (β := Empty)) c) *
    encode (e.trans (pad D Empty)) - encode (d.trans (pad D Empty)) * A‖ ≤ 0
  rw [pad_columns _ h,sub_self,norm_zero]

theorem quick_acts (h : Program.eval c * encode d = encode d * B) : (quick c).Acts d B 0 :=
  quick_maps h

def reverse (p : Procedure D) : Procedure D where
  Aux := p.Aux
  program := Program.inverse p.program

omit [Fintype D] in
theorem Fits.reverse (hp : p.Fits v a) : p.reverse.Fits v a :=
  ⟨hp.memory, by change (Program.inverse p.program).length ≤ v; simpa using hp.length,
    hp.depth.inverse⟩

theorem Idle.reverse (hp : p.Idle) : p.reverse.Idle := Sends.inverse hp

theorem Acts.reverse (hp : p.Acts d B r) (hb : Bᴴ * B = 1) : p.reverse.Acts d Bᴴ r := by
  unfold Acts Procedure.reverse
  dsimp only
  rw [Program.eval_inverse,inverse_clean_error _ _ _ (Program.unitary _).1 hb]
  exact hp

end CoulombDynamics.Partition.Procedure
