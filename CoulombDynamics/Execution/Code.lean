module

public import CoulombDynamics.Execution.DoubleControl
public import CoulombDynamics.Execution.Composition

/-!
# A language closed under adding a control

One instruction compiles to one counted gate. The library of instructions
is used for construction only. Lower bounds quantify over every Gate.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix

inductive Instruction (W : Type) where
  | one (t : W) (a : Pulse)
  | two (t c : W) (h : t ≠ c) (b : Bit) (a : Pulse)

abbrev Code (W : Type) := List (Instruction W)

variable {W U : Type}

namespace Instruction

def gate : Instruction W → Gate W
  | .one t a => unary t a
  | .two t c h b a => binary t c h b a

def inverse : Instruction W → Instruction W
  | .one t a => .one t a.inverse
  | .two t c h b a => .two t c h b a.inverse

def map (e : U ↪ W) : Instruction U → Instruction W
  | .one t a => .one (e t) a
  | .two t c h b a => .two (e t) (e c) (e.injective.ne h) b a

theorem gate_map (e : U ↪ W) (a : Instruction U) : (a.map e).gate = a.gate.map e := by
  cases a with
  | one t a => rfl
  | two t c h b a =>
    have he : twoWires (e t) (e c) (e.injective.ne h) = (twoWires t c h).trans e := by
      ext i
      fin_cases i <;> rfl
    simp only [map, gate, Gate.map, binary, he]
    rfl

theorem gate_inverse (a : Instruction W) : a.inverse.gate.eval = a.gate.evalᴴ := by
  cases a with
  | one t a =>
    change place (oneWire t) (a.inverse.matrix.submatrix _ _) =
      (place (oneWire t) (a.matrix.submatrix _ _))ᴴ
    rw [Pulse.matrix_inverse, place_star, conjTranspose_submatrix]
  | two t c h b a =>
    change place (twoWires t c h) ((blockDiagonal (whenBit b a.inverse.matrix)).submatrix _ _) =
      (place (twoWires t c h) ((blockDiagonal (whenBit b a.matrix)).submatrix _ _))ᴴ
    rw [place_star, conjTranspose_submatrix, blockDiagonal_conjTranspose, Pulse.matrix_inverse]
    have hf : (fun i => (whenBit b a.matrix i)ᴴ) = whenBit b a.matrixᴴ := by
      funext i
      by_cases hi : i = b <;> simp [whenBit, hi]
    rw [hf]

end Instruction

namespace Code

def compile (p : Code W) : Program W := p.map Instruction.gate

def inverse (p : Code W) : Code W := p.reverse.map Instruction.inverse

def onWires (e : U ↪ W) (p : Code U) : Code W := p.map (Instruction.map e)

@[simp] theorem length_compile (p : Code W) : (compile p).length = p.length :=
  List.length_map _

@[simp] theorem length_inverse (p : Code W) : (inverse p).length = p.length := by simp [inverse]

@[simp] theorem length_onWires (e : U ↪ W) (p : Code U) :
    (onWires e p).length = p.length := List.length_map _

@[simp] theorem compile_nil : compile ([] : Code W) = [] := rfl

@[simp] theorem compile_cons (a : Instruction W) (p : Code W) :
    compile (a :: p) = a.gate :: compile p := rfl

@[simp] theorem compile_append (p q : Code W) :
    compile (p ++ q) = compile p ++ compile q := List.map_append

@[simp] theorem compile_onWires (e : U ↪ W) (p : Code U) :
    compile (onWires e p) = Program.onWires e (compile p) := by
  simp [compile, onWires, Program.onWires, Function.comp_def, Instruction.gate_map]

variable [Fintype W] [DecidableEq W]

def eval (p : Code W) : Operator W := Program.eval (compile p)

@[simp] theorem eval_nil : eval ([] : Code W) = 1 := rfl

@[simp] theorem eval_cons (a : Instruction W) (p : Code W) :
    eval (a :: p) = eval p * a.gate.eval := rfl

@[simp] theorem eval_append (p q : Code W) : eval (p ++ q) = eval q * eval p := by
  rw [eval, compile_append, Program.eval_append]
  rfl

@[simp] theorem eval_onWires [Fintype U] [DecidableEq U] (e : U ↪ W) (p : Code U) :
    eval (onWires e p) = place e (eval p) := by
  rw [eval, compile_onWires, Program.eval_onWires]
  rfl

theorem unitary (p : Code W) : eval p ∈ unitaryGroup _ ℂ := Program.unitary _

@[simp] theorem eval_inverse (p : Code W) : eval (inverse p) = (eval p)ᴴ := by
  induction p with
  | nil => simp [inverse]
  | cons a p ih =>
    rw [show inverse (a :: p) = inverse p ++ [a.inverse] by simp [inverse],
      eval_append, eval_cons, eval_nil, one_mul, Instruction.gate_inverse, ih, eval_cons,
      conjTranspose_mul]

end Code
end CoulombDynamics.Execution
