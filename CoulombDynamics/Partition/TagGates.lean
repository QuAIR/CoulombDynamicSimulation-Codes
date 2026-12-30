module

public import CoulombDynamics.Partition.Coin

/-!
# The two physical activation wires

The outer wire has weight one and the inner wire has weight two. The
conditioning gates preserve every idle code, including the unused fourth
one. Their action is block diagonal on the entire register.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Tag

open Matrix Execution

variable {W ι : Type}

abbrev Wires (W : Type) := (W ⊕ Unit) ⊕ Unit
def hi (W : Type) : Wires W := .inl (.inr ())
def lo (W : Type) : Wires W := .inr ()

def data (x : Bits (Wires W)) : Bits W := fun i => x (.inl (.inl i))

def digits : Bit × Bit ≃ Fin 4 := finProdFinEquiv

def unpack (W : Type) : Bits (Wires W) ≃ Bits W × Fin 4 :=
  (splitControl (W ⊕ Unit)).trans
    (((splitControl W).prodCongr (Equiv.refl Bit)).trans
      ((Equiv.prodAssoc (Bits W) Bit Bit).trans ((Equiv.refl _).prodCongr digits)))

theorem unpack_apply (x : Bits (Wires W)) :
    unpack W x = (data x, digits (x (hi W), x (lo W))) := rfl

theorem digits_zero (a b : Bit) : digits (a,b) = 0 ↔ a = 0 ∧ b = 0 := by
  change digits (a, b) = digits (0, 0) ↔ _
  rw [digits.injective.eq_iff, Prod.mk.injEq]

theorem digits_eq (a b c d : Bit) : digits (a,b) = digits (c,d) ↔ a = c ∧ b = d := by
  rw [digits.injective.eq_iff, Prod.mk.injEq]

def enable (p : Code W) := Code.control 0 (Code.control 0 p)

theorem enable_length (p : Code W) : (enable p).length ≤ 25 * p.length := by
  have h₁ := Code.length_control 0 p
  have h₂ := Code.length_control 0 (Code.control 0 p)
  unfold enable
  omega

def prepare (p : Probability) (upper : Bool) : Code (Wires W) :=
  [.one (if upper then hi W else lo W) p.pulse]

@[simp] theorem prepare_length (p : Probability) (upper : Bool) :
    (prepare (W := W) p upper).length = 1 := rfl

def initial (E : Matrix (Bits W) ι ℂ) : Matrix (Bits (Wires W)) ι ℂ :=
  Matrix.of fun x i => if x (hi W) = 0 ∧ x (lo W) = 0 then E (data x) i else 0

variable [Fintype W] [DecidableEq W]

theorem enable_eval (p : Code W) : Code.eval (enable p) =
    (Partition.controlled (Code.eval p)).submatrix (unpack W) (unpack W) := by
  ext x y
  rw [enable, Code.eval_control, Code.eval_control, Execution.controlled, submatrix_apply,
    blockDiagonal_apply, Partition.controlled, submatrix_apply, blockDiagonal_apply,
    unpack_apply, unpack_apply]
  change (if x (lo W) = y (lo W)
    then (if x (lo W) = 0 then Execution.controlled 0 (Code.eval p) else 1)
      (x ∘ Sum.inl) (y ∘ Sum.inl) else 0) = _
  have he : x ∘ Sum.inl = y ∘ Sum.inl ↔ data x = data y ∧ x (hi W) = y (hi W) := by
    rw [← (splitControl W).injective.eq_iff]
    change (data x, x (hi W)) = (data y, y (hi W)) ↔ _
    rw [Prod.mk.injEq]
  have hh {α : Type} (P : Prop) [Decidable P] (A B : Matrix α α ℂ) (i j : α) :
      (if P then A else B) i j = if P then A i j else B i j := by split <;> rfl
  simp only [digits_eq, digits_zero, hh, Execution.controlled, submatrix_apply,
    blockDiagonal_apply, Matrix.one_apply, he]
  change (if x (lo W) = y (lo W) then
    if x (lo W) = 0 then
      if x (hi W) = y (hi W) then
        if x (hi W) = 0 then Code.eval p (data x) (data y)
        else if data x = data y then 1 else 0
      else 0
    else if data x = data y ∧ x (hi W) = y (hi W) then 1 else 0
    else 0) = _
  split_ifs <;> grind

theorem prepare_eval (p : Probability) (upper : Bool) (E : Matrix (Bits W) ι ℂ) :
    Code.eval (prepare p upper) * initial E =
      (tagged E p.val (if upper then 2 else 1)).submatrix (unpack W) id := by
  ext x i
  let t := if upper then hi W else lo W
  let ψ := fun y => initial E y i
  have hz : line t x ψ 1 = 0 := by
    cases upper <;> simp [line, ψ, t, initial, hi, lo]
  have hd (t : Wires W) (ht : t = hi W ∨ t = lo W) :
      data (Function.update x t 0) = data x := by
    funext k
    rcases ht with rfl | rfl <;> simp [data, hi, lo]
  rw [prepare, Code.eval_cons, Code.eval_nil, Matrix.one_mul, Instruction.gate]
  change ((unary t p.pulse).eval *ᵥ ψ) x = _
  rw [unary_mulVec, p.pulse_apply _ hz, submatrix_apply, unpack_apply]
  have hu : t = hi W ∨ t = lo W := by unfold t; split <;> simp
  simp only [line, ψ, initial, of_apply, hd t hu, tagged, stack, labelMap]
  have hbit (i : Bit) : i = 0 ∨ i = 1 := by fin_cases i <;> decide
  cases upper <;> simp only [t, Bool.false_eq_true, ite_false, ite_true, hi, lo,
    Function.update_self, Function.update_of_ne, ne_eq, reduceCtorEq, not_false_eq_true]
  all_goals
    obtain ha | ha := hbit (x (.inl (.inr ())))
    all_goals
      obtain hb | hb := hbit (x (.inr ()))
      all_goals
        simp [ha, hb, digits, finProdFinEquiv, Probability.first, Probability.second,
          Matrix.smul_apply]

end CoulombDynamics.Partition.Tag
