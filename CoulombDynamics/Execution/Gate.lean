module

public import CoulombDynamics.Execution.Placement

/-!
# The elementary logical gate model

A token stores a one- or two-qubit unitary. A gate adds a placement. Programs
are in chronological order, so the last gate multiplies on the left.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Execution

open Matrix

structure Token where
  width : ℕ
  legal : width = 1 ∨ width = 2
  matrix : Operator (Fin width)
  unitary : matrix ∈ unitaryGroup _ ℂ

def Token.inverse (t : Token) : Token where
  width := t.width
  legal := t.legal
  matrix := t.matrixᴴ
  unitary := by
    rw [mem_unitaryGroup_iff]
    change t.matrixᴴ * t.matrixᴴᴴ = 1
    rw [conjTranspose_conjTranspose]
    exact t.unitary.1

structure Gate (W : Type) where
  token : Token
  wires : Fin token.width ↪ W

variable {U V W : Type}

namespace Gate

def eval (a : Gate W) : Operator W := place a.wires a.token.matrix

def map (e : U ↪ W) (a : Gate U) : Gate W := ⟨a.token, a.wires.trans e⟩

def inverse (a : Gate W) : Gate W := ⟨a.token.inverse, a.wires⟩

def support (a : Gate W) : Finset W := Finset.univ.map a.wires

theorem card_support (a : Gate W) : a.support.card ≤ 2 := by
  rw [support, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have := a.token.legal
  omega

theorem mem_support (a : Gate W) (w : W) : w ∈ a.support ↔ w ∈ Set.range a.wires := by
  simp [support, Set.mem_range]

@[simp] theorem eval_map (e : U ↪ W) (a : Gate U) :
    (map e a).eval = place e a.eval :=
  (place_trans a.wires e a.token.matrix).symm

@[simp] theorem eval_inverse (a : Gate W) : a.inverse.eval = a.evalᴴ :=
  (place_star a.wires a.token.matrix).symm

theorem unitary [Fintype W] [DecidableEq W] (a : Gate W) : a.eval ∈ unitaryGroup _ ℂ :=
  place_unitary _ a.token.unitary

end Gate

abbrev Program (W : Type) := List (Gate W)

namespace Program

def onWires (e : U ↪ W) (p : Program U) : Program W := p.map (Gate.map e)

def inverse (p : Program W) : Program W := p.reverse.map Gate.inverse

@[simp] theorem length_onWires (e : U ↪ W) (p : Program U) :
    (onWires e p).length = p.length := List.length_map _

@[simp] theorem length_inverse (p : Program W) : (inverse p).length = p.length := by
  simp [inverse]

@[simp] theorem onWires_append (e : U ↪ W) (p q : Program U) :
    onWires e (p ++ q) = onWires e p ++ onWires e q := List.map_append

theorem onWires_trans (e : U ↪ V) (f : V ↪ W) (p : Program U) :
    onWires f (onWires e p) = onWires (e.trans f) p := by
  unfold onWires
  rw [List.map_map]
  rfl

variable [Fintype W] [DecidableEq W]

def eval : Program W → Operator W
  | [] => 1
  | a :: p => eval p * a.eval

@[simp] theorem eval_nil : eval ([] : Program W) = 1 := rfl

@[simp] theorem eval_cons (a : Gate W) (p : Program W) : eval (a :: p) = eval p * a.eval := rfl

@[simp] theorem eval_singleton (a : Gate W) : eval [a] = a.eval := by simp

@[simp] theorem eval_append (p q : Program W) : eval (p ++ q) = eval q * eval p := by
  induction p with
  | nil => simp
  | cons a p ih => simp only [List.cons_append, eval_cons, ih, mul_assoc]

theorem unitary (p : Program W) : eval p ∈ unitaryGroup _ ℂ := by
  induction p with
  | nil => exact (unitaryGroup _ ℂ).one_mem
  | cons a p ih => exact (unitaryGroup _ ℂ).mul_mem ih a.unitary

@[simp] theorem eval_inverse (p : Program W) : eval (inverse p) = (eval p)ᴴ := by
  induction p with
  | nil => simp [inverse]
  | cons a p ih =>
    rw [show inverse (a :: p) = inverse p ++ [a.inverse] by simp [inverse],
      eval_append, eval_singleton, Gate.eval_inverse, ih, eval_cons, conjTranspose_mul]

@[simp] theorem uncompute (p : Program W) : eval (p ++ inverse p) = 1 := by
  rw [eval_append, eval_inverse]
  exact (unitary p).1

@[simp] theorem compute (p : Program W) : eval (inverse p ++ p) = 1 := by
  rw [eval_append, eval_inverse]
  exact (unitary p).2

@[simp] theorem eval_onWires [Fintype U] [DecidableEq U] (e : U ↪ W) (p : Program U) :
    eval (onWires e p) = place e (eval p) := by
  induction p with
  | nil => simp [onWires]
  | cons a p ih =>
    rw [show onWires e (a :: p) = Gate.map e a :: onWires e p from rfl,
      eval_cons, ih, Gate.eval_map, eval_cons, place_mul]

end Program
end CoulombDynamics.Execution
