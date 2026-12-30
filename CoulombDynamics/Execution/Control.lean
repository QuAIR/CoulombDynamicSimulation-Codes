module

public import CoulombDynamics.Execution.Code

/-!
# Coherent control of a complete instruction list

The control is the last summand. No workspace is introduced. Evaluation
is exactly block diagonal on the active and idle branches, even if the input
is in superposition or entangled with additional wires.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix Function.Embedding
open scoped Classical

variable {W : Type}

def splitControl (W : Type) : Bits (W ⊕ Unit) ≃ Bits W × Bit where
  toFun x := (x ∘ Sum.inl, x (.inr ()))
  invFun y := Sum.elim y.1 (fun _ => y.2)
  left_inv x := by funext i; cases i <;> rfl
  right_inv _ := rfl

def controlGate (s : Bit) : Instruction W → Code (W ⊕ Unit)
  | .one t a => [.two (.inl t) (.inr ()) (by simp) s a]
  | .two t c h b a =>
    [.two (.inl t) (.inl c) (by simpa using h) b a.half,
     .two (.inl c) (.inr ()) (by simp) s notPulse,
     .two (.inl t) (.inl c) (by simpa using h) b a.half.inverse,
     .two (.inl c) (.inr ()) (by simp) s notPulse,
     .two (.inl t) (.inr ()) (by simp) s a.half]

theorem length_controlGate (s : Bit) (a : Instruction W) :
    (controlGate s a).length ≤ 5 := by
  cases a <;> simp [controlGate]

def Code.control (s : Bit) (p : Code W) : Code (W ⊕ Unit) := p.flatMap (controlGate s)

theorem Code.length_control (s : Bit) (p : Code W) : (control s p).length ≤ 5 * p.length := by
  induction p with
  | nil => simp [control]
  | cons a p ih =>
    rw [show control s (a :: p) = controlGate s a ++ control s p from rfl,
      List.length_append, List.length_cons]
    have := length_controlGate s a
    omega

variable [Fintype W] [DecidableEq W]

def controlled (s : Bit) (A : Operator W) : Operator (W ⊕ Unit) :=
  (blockDiagonal (fun i => if i = s then A else 1)).submatrix (splitControl W) (splitControl W)

omit [DecidableEq W] in
@[simp] theorem controlled_one (s : Bit) : controlled s (1 : Operator W) = 1 := by
  unfold controlled
  simp only [ite_self]
  rw [show (fun _ : Bit => (1 : Operator W)) = 1 from rfl, blockDiagonal_one, submatrix_one_equiv]

theorem controlled_mul (s : Bit) (A B : Operator W) :
    controlled s (A * B) = controlled s A * controlled s B := by
  unfold controlled
  rw [submatrix_mul_equiv, ← blockDiagonal_mul]
  congr 2
  funext i
  by_cases hi : i = s <;> simp [hi]

omit [DecidableEq W] in
theorem controlled_active (s : Bit) (A : Operator W) (x y : Bits (W ⊕ Unit))
    (h : x (.inr ()) = s) : controlled s A x y = place inl A x y := by
  rw [controlled, submatrix_apply, blockDiagonal_apply, place_apply]
  have hrest : rest inl x = rest inl y ↔ x (.inr ()) = y (.inr ()) := by
    rw [rest_left]
    exact ⟨fun he => congrFun he (), fun he => funext fun _ => he⟩
  change (if x (.inr ()) = y (.inr ()) then (if x (.inr ()) = s then A else 1)
    (x ∘ Sum.inl) (y ∘ Sum.inl) else 0) = _
  simp only [ite_eq_left h, hrest]
  split <;> simp
  rfl

omit [DecidableEq W] in
theorem controlled_idle (s : Bit) (A : Operator W) (x y : Bits (W ⊕ Unit))
    (h : x (.inr ()) ≠ s) : controlled s A x y = (1 : Operator (W ⊕ Unit)) x y := by
  rw [← controlled_one (W:=W) s]
  simp only [controlled, submatrix_apply, blockDiagonal_apply]
  change (if x (.inr ()) = y (.inr ()) then (if x (.inr ()) = s then A else 1)
    (x ∘ Sum.inl) (y ∘ Sum.inl) else 0) = _
  rw [ite_eq_right h]
  simp only [ite_self]
  rfl

theorem controlled_mulVec (s : Bit) (A : Operator W) (ψ : Bits (W ⊕ Unit) → ℂ)
    (x : Bits (W ⊕ Unit)) : (controlled s A *ᵥ ψ) x =
      if x (.inr ()) = s then (place inl A *ᵥ ψ) x else ψ x := by
  by_cases h : x (.inr ()) = s
  · rw [ite_eq_left h]
    exact congrArg (fun f => dotProduct f ψ) (funext fun y => controlled_active s A x y h)
  · rw [ite_eq_right h]
    exact (congrArg (fun f => dotProduct f ψ)
      (funext fun y => controlled_idle s A x y h)).trans
      (congrFun (one_mulVec ψ) x)

theorem eval_controlGate (s : Bit) (a : Instruction W) :
    Code.eval (controlGate s a) = controlled s a.gate.eval := by
  apply Matrix.ext_of_mulVec_single
  intro i
  funext x
  rw [controlled_mulVec, ← Gate.eval_map, ← Instruction.gate_map]
  cases a with
  | one t a =>
    rw [controlGate, Code.eval_cons, Code.eval_nil, one_mul, Instruction.gate]
    change ((binary (.inl t) (.inr ()) (by simp) s a).eval *ᵥ _) x = _
    rw [binary_mulVec]
    by_cases hx : x (.inr ()) = s
    · rw [ite_eq_left hx, whenBit, ite_eq_left hx, Instruction.map, Instruction.gate,
        unary_mulVec]
      rfl
    · rw [ite_eq_right hx, whenBit, ite_eq_right hx, one_mulVec, line_self]
  | two t c h b a =>
    change (Program.eval (doubleControl (.inl t) (.inl c) (.inr ()) (by simpa using h)
      (by simp) (by simp) b s a) *ᵥ _) x = _
    rw [doubleControl_mulVec]
    by_cases hx : x (.inr ()) = s
    · rw [ite_eq_left hx, whenBit, ite_eq_left hx, Instruction.map, Instruction.gate,
        binary_mulVec]
      rfl
    · rw [ite_eq_right hx, whenBit, ite_eq_right hx, one_mulVec, line_self]

@[simp] theorem Code.eval_control (s : Bit) (p : Code W) :
    eval (control s p) = controlled s (eval p) := by
  induction p with
  | nil => simp [control]
  | cons a p ih =>
    rw [show control s (a :: p) = controlGate s a ++ control s p from rfl, eval_append,
      ih, eval_controlGate, eval_cons, controlled_mul]

end CoulombDynamics.Execution
