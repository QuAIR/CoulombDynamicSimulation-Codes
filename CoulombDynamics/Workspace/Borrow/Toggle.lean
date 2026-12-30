module

public import CoulombDynamics.Workspace.Copy

/-!
# Elementary reversible bit operations

The programs below operate on named wires and compile to the same pulse
instructions as the main solver. Their basis-column equalities track
phases and all spectator wires.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix

variable {U W : Type}

/-- A CNOT gate with positive control. -/
def xorBit (t c : W) (h : t ≠ c) : Code W := [.two t c h 1 notPulse]

/-- A Toffoli gate with either polarity on each control. -/
def twoBit (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) : Code W :=
  [.two t c htc b notPulse.half, .two c d hcd s notPulse,
    .two t c htc b notPulse.half.inverse, .two c d hcd s notPulse, .two t d htd s notPulse.half]

theorem xorBit_printable (t c : W) (h : t ≠ c) : Code.Printable 1 (xorBit t c h) :=
  .cons (Pulse.Printable.flip _) .nil

theorem twoBit_printable (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) : Code.Printable 1 (twoBit t c d htc htd hcd b s) :=
  .cons (Pulse.Printable.flip 0).half (.cons (Pulse.Printable.flip 1)
    (.cons (Pulse.Printable.flip 0).half.inverse (.cons (Pulse.Printable.flip 1)
      (.cons (Pulse.Printable.flip 0).half .nil))))

def xorBit_labelled (t c : W) (h : t ≠ c) : Code.Labelled 1 (xorBit t c h) :=
  .cons (Pulse.Label.flip _) .nil

def twoBit_labelled (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) : Code.Labelled 1 (twoBit t c d htc htd hcd b s) :=
  .cons (Pulse.Label.flip 0).half (.cons (Pulse.Label.flip 1)
    (.cons (Pulse.Label.flip 0).half.inverse (.cons (Pulse.Label.flip 1)
      (.cons (Pulse.Label.flip 0).half .nil))))

@[simp] theorem length_xorBit (t c : W) (h : t ≠ c) :
    (xorBit t c h).length = 1 := rfl

@[simp] theorem length_twoBit (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) : (twoBit t c d htc htd hcd b s).length = 5 := rfl

variable [Fintype W] [DecidableEq W]

def Moves (p : Code W) (x y : Bits W) : Prop := Sends (Code.compile p) x y

theorem Moves.eval {p : Code W} {x y : Bits W} (h : Moves p x y) :
    Code.eval p *ᵥ ket x = ket y := h

@[simp] theorem Moves.nil (x : Bits W) : Moves [] x x := by
  simp [Moves, Sends]

theorem Moves.append {p q : Code W} {x y z : Bits W} (h : Moves p x y) (g : Moves q y z) :
    Moves (p ++ q) x z := by
  rw [Moves, Code.compile_append]
  exact Sends.append h g

theorem Moves.inverse {p : Code W} {x y : Bits W} (h : Moves p x y) :
    Moves (Code.inverse p) y x := by
  change Code.eval _ *ᵥ _ = _
  rw [Code.eval_inverse, ← h.eval, mulVec_mulVec, show (Code.eval p)ᴴ * Code.eval p = 1
    from (Code.unitary p).1, one_mulVec]

theorem Moves.onWires [Fintype U] [DecidableEq U] {p : Code U} (e : U ↪ W)
    {x y : Bits W} (h : Moves p (x ∘ e) (y ∘ e)) (hr : rest e y = rest e x) :
    Moves (Code.onWires e p) x y := by
  rw [Moves, Code.compile_onWires]
  exact Sends.onWires e h hr

theorem Moves.single {x : Bits W} {t : W} :
    Moves [.one t notPulse] x (Function.update x t (flipBit (x t))) :=
  unary_not _ _

theorem xorBit_moves (t c : W) (h : t ≠ c) (x : Bits W) :
    Moves (xorBit t c h) x (Function.update x t (x t + x c)) := by
  have he := binary_not t c h 1 x
  simp only [toggle, bit_flip_add] at he
  change Sends [binary t c h 1 notPulse] x _
  revert he
  generalize x c = b
  fin_cases b <;> simp

def conditionalFlip (t c d : W) (b s : Bit) (x : Bits W) : Bits W :=
  if x c = b ∧ x d = s then Function.update x t (flipBit (x t)) else x

omit [Fintype W] in
theorem conditionalFlip_twice (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (b s : Bit) :
    Function.Involutive (conditionalFlip t c d b s) := by
  intro x
  by_cases h : x c = b ∧ x d = s
  · simp [conditionalFlip, h.1, h.2, htc.symm, htd.symm]
  simp [conditionalFlip, h]

theorem twoBit_moves (t c d : W) (htc : t ≠ c) (htd : t ≠ d) (hcd : c ≠ d)
    (b s : Bit) (x : Bits W) :
    Moves (twoBit t c d htc htd hcd b s) x (conditionalFlip t c d b s x) := by
  change Program.eval (doubleControl t c d htc htd hcd b s notPulse) *ᵥ ket x = _
  funext y
  have he : ket (conditionalFlip t c d b s x) y = ket x (conditionalFlip t c d b s y) := by
    simp only [ket_apply, (conditionalFlip_twice t c d htc htd b s).eq_iff]
  rw [doubleControl_mulVec, he]
  by_cases hb : y c = b <;> by_cases hs : y d = s <;>
    simp [whenBit, conditionalFlip, hb, hs, notPulse_mulVec, line, Function.update_eq_self]

end CoulombDynamics.Workspace.Borrow
