module

public import CoulombDynamics.Partition.Reindex
public import Mathlib.LinearAlgebra.Matrix.DotProduct

/-!
# Exact columns from a rectangular compression

An isometric compressed matrix accounts for the entire norm of each
valid input. Thus the gate list returns even the unused ancillas clean.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution Matrix
open scoped Classical ComplexOrder Matrix.Norms.L2Operator

variable {α β κ W : Type} [Fintype α] [DecidableEq α]
  [Fintype β] [DecidableEq β] [Fintype κ] [DecidableEq κ]

omit [Fintype α] [DecidableEq β] in
theorem joint_gram_ext (A B : Matrix β α ℂ) (ha : Aᴴ * A = 1) (hb : Bᴴ * B = 1)
    (h : Bᴴ * A = 1) : A = B := by
  have h' := congrArg Matrix.conjTranspose h
  rw [conjTranspose_mul,conjTranspose_conjTranspose,conjTranspose_one] at h'
  apply sub_eq_zero.mp
  apply Matrix.conjTranspose_mul_self_eq_zero.mp
  rw [conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    ha, hb, h, h', sub_self]

omit [Fintype α] in
theorem exact_columns (U : Matrix κ κ ℂ) (e : α ↪ κ) (d : β ↪ κ)
    (V : Matrix β α ℂ) (hu : Uᴴ * U = 1) (hv : Vᴴ * V = 1)
    (h : ∀ x y, U (d x) (e y) = V x y) : U * encode e = encode d * V := by
  have hh : U.submatrix d e = V := Matrix.ext h
  refine joint_gram_ext _ _ (gram_comp _ _ hu (encode_isometry e))
    (gram_comp _ _ (encode_isometry d) hv) ?_
  rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc (encode d)ᴴ,
    compress_rect,hh,hv]

omit [Fintype α] [DecidableEq α] in
theorem entry_of_columns (U : Matrix κ κ ℂ) (e : α ↪ κ) (d : β ↪ κ)
    (V : Matrix β α ℂ) (h : U * encode e = encode d * V) (x : β) (y : α) :
    U (d x) (e y) = V x y := by
  have he := congrArg (fun M => (encode d)ᴴ * M) h
  rw [← Matrix.mul_assoc,← Matrix.mul_assoc,compress_rect,encode_isometry,Matrix.one_mul] at he
  exact congrFun (congrFun he x) y

omit [Fintype α] in
theorem exact_gate [Fintype W] [DecidableEq W] (p : Program W)
    (e : α ↪ Bits W) (d : β ↪ Bits W) (V : Matrix β α ℂ) (hv : Vᴴ * V = 1)
    (h : ∀ x y, Program.eval p (d x) (e y) = V x y) :
    Program.eval p * encode e = encode d * V :=
  exact_columns _ _ _ _ (Program.unitary p).1 hv h

end CoulombDynamics.Partition
