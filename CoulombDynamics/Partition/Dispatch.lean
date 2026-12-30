module

public import CoulombDynamics.Partition.FormMatch
public import CoulombDynamics.Partition.ParcelMatch
public import CoulombDynamics.Partition.PhaseRows

/-!
# The classical routing interface at one recursive call

The instructions are computed from immutable headers and coherent keys.
They consist of two one-based addresses, a fresh child header, and a unary
phase word. Each instruction is a row of fixed polynomial width.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open Workspace Execution ColorWord ControlWord
open scoped Classical
set_option synthInstance.maxSize 4096

variable {n m g N Q P S R w : ℕ} {J V σ : Type}

namespace Dispatch

abbrev Input (N Q P w : ℕ) := Header w ⊕ Internal N Q P
abbrev Output (Q w : ℕ) := Fin w ⊕ Fin w ⊕ Header w ⊕ Fin (innerCount Q + 1)

abbrev Plan (N Q P S w : ℕ) :=
  Network (Fin S × Input N Q P w) (Fin S × Output Q w)

def line (w : ℕ) (a b : ℕ) (t : Bits (Header w)) (s : Bits (Fin (innerCount Q+1))) :
    Bits (Output Q w) :=
  Sum.elim (digits w a) (Sum.elim (digits w b) (Sum.elim t s))

def sheet (w : ℕ) (a b : Fin S → ℕ) (t : Fin S → Bits (Header w)) (s : Bits (PhaseBits S (innerCount Q))) :
    Bits (Fin S × Output Q w) := Function.uncurry fun i => line (Q := Q) w (a i) (b i) (t i)
      (Function.curry s i)

theorem sheet_zero (Q S w : ℕ) : sheet (Q := Q) (S := S) w 0 0 0 0 = 0 := by
  funext i
  rcases i with ⟨j,k|k|k|k⟩
  · change digits w 0 k = 0
    rw [digits_zero]; rfl
  · change digits w 0 k = 0
    rw [digits_zero]; rfl
  · rfl
  rfl

end Dispatch

namespace Layout

variable (A : Layout N S J V) (D : System n m g N w σ V) (z : A.Names Q P)

def given : Bits (Fin S × Dispatch.Input N Q P w) :=
  Function.uncurry fun i => Sum.elim (Function.curry (A.headers D) i) (Function.curry (A.controls z) i)

variable [Fintype J] [NeZero Q] (hQ : 4 ≤ Q) (R : ℕ)

def requested :=
  let F := A.splitAt z D hQ R
  Dispatch.sheet (Q := Q) w F.formCodes F.parcelCodes (F.sketches w) (A.phaseBits z R)

def consumed :=
  let F := A.splitAt z D hQ R
  Dispatch.sheet (Q := Q) w F.formCodes F.parcelCodes 0 (A.phaseBits z R)

end Layout

end CoulombDynamics.Partition.Window
