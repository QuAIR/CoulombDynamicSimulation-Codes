module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.PrintArithmetic
public import CoulombDynamics.Workspace.Reflection
public import CoulombDynamics.Workspace.Free

/-!
# Rotation widths for a signed word, a zero test and kinetic energy
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

open CoulombDynamics.Uniform CoulombDynamics.Frame

variable {W : Type} {b d w : ℕ} {t a : ℝ}

theorem binary_place (j : ℕ) : Height j (2^j) := by
  simpa using Height.of_nat (w:=j) (2^j) le_rfl

theorem binary_step (s : ℕ) : Height s (unitError s) := by
  simpa [unitError] using (binary_place s).inv

theorem wordPhase_printable (w : ℕ) (h : Height b t) : Code.Printable (b+w) (wordPhase w t) :=
  sweep_printable _ fun i =>
    .cons (.phase ((h.mul (binary_place i.val)).mono (Nat.add_le_add_left i.isLt.le _))) .nil

theorem signedPhase_printable (w : ℕ) (h : Height b t) :
    Code.Printable (b+w) (signedPhase w t) := by
  apply sweep_printable
  intro i
  have ht := (h.mul (binary_place i.val)).mono (Nat.add_le_add_left i.isLt.le _)
  exact .append (.cons (.phase ht) .nil) (.cons (.phase ht.neg) .nil)

theorem scalarPhase_printable (j : W) (h : Scaled b t) :
    Code.Printable b (scalarPhase j t) := by
  have hq : Code.Printable b [.one j (phasePulse t)] := .cons ⟨Height.one _,h⟩ .nil
  have hf : Code.Printable b [.one j notPulse] := .cons (.flip _) .nil
  exact hq.append ((hf.append hq).append hf.inverse)

theorem productPhase_printable [DecidableEq W] (i j : W) (h : Height b t) :
    Code.Printable b (productPhase i j t) := by
  unfold productPhase
  split <;> exact .cons (.phase h) .nil

theorem squarePhase_printable (w : ℕ) (h : Height b t) :
    Code.Printable (b+2*w) (squarePhase w t) := by
  apply sweep_printable
  intro i
  apply sweep_printable
  intro j
  exact productPhase_printable i j (((h.mul (binary_place i.val)).mul
    (binary_place j.val)).mono (by omega))

theorem centeredSquare_printable (j : Fin w) (ht : Height b t) (ha : Height d a) :
    Code.Printable (b+2*w+2*d+1) (centeredSquare j t a) := by
  have h₂ : Height 1 2 := by simpa using binary_place 1
  exact .append (.append ((squarePhase_printable w ht).mono (by omega))
    ((wordPhase_printable w ((h₂.neg.mul ht).mul ha)).mono (by omega)))
    (scalarPhase_printable j (.inl ((ht.mul (ha.pow 2)).mono (by omega))))

theorem Free.circuit_printable {m : ℕ} (n g : ℕ) (W : Type) (hm : 1 ≤ m) (ht : Height b t) :
    Code.Printable (b+4*Nat.clog 2 (2*m+1)+1) (circuit n g W hm t) := by
  apply sweep_printable
  intro i
  have h : m ≤ 2^Nat.clog 2 (2*m+1) :=
    (show m ≤ 2*m+1 by omega).trans (Nat.le_pow_clog (by decide) _)
  exact ((centeredSquare_printable (first hm) ht (Height.of_nat _ h)).onWires _).mono (by omega)

namespace Reflection

theorem reflect_printable (I : Type) [Fintype I] [Address I] : Code.Printable 1 (reflect I) := by
  have hs := Borrow.scan_printable (0 : Word (Fintype.card I)) (Fintype.card I)
  exact ((hs.append (.cons (.sign _) .nil)).append hs.inverse).onWires _

theorem opposite_printable (I : Type) [Fintype I] [Address I] : Code.Printable 1 (opposite I) :=
  (reflect_printable I).append (scalarPhase_printable _ (.pi _))

end Reflection

end CoulombDynamics.Workspace
