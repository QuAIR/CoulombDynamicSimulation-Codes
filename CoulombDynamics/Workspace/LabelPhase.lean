module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.LabelArithmetic
public import CoulombDynamics.Leaf.RationalWord
public import CoulombDynamics.Workspace.Reflection
public import CoulombDynamics.Workspace.Free

/-!
# Generating the phase and reflection instructions
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

open CoulombDynamics.Uniform CoulombDynamics.Frame

variable {W : Type} {b d w : ℕ} {t a : ℝ}

open Leaf (RationalWord)

def binary_place_labelled (j : ℕ) : RationalWord j (2^j) :=
  (RationalWord.nat (a:=j) (2^j) le_rfl).congr (by simp)

def binary_step_labelled (s : ℕ) : RationalWord s (unitError s) :=
  (binary_place_labelled s).inv.congr (by simp [unitError])

def labelPhase (h : RationalWord b t) : Pulse.Label b (phasePulse t) :=
  .phase h.size h.sound

def negativeWord (h : RationalWord b t) : RationalWord b (-t) :=
  ⟨h.word.negative,h.size.negative,by simp [h.sound]⟩

def wordPhase_labelled (w : ℕ) (h : RationalWord b t) : Code.Labelled (b+w) (wordPhase w t) :=
  sweep_labelled _ fun i =>
    .cons (labelPhase ((h.mul (binary_place_labelled i.val)).mono (Nat.add_le_add_left i.isLt.le _))) .nil

def signedPhase_labelled (w : ℕ) (h : RationalWord b t) :
    Code.Labelled (b+w) (signedPhase w t) := by
  apply sweep_labelled
  intro i
  let ht := (h.mul (binary_place_labelled i.val)).mono (Nat.add_le_add_left i.isLt.le _)
  exact .append (.cons (labelPhase ht) .nil) (.cons (labelPhase (negativeWord ht)) .nil)

def scalarPhase_labelled (j : W) (h : Pulse.Label b (phasePulse t)) :
    Code.Labelled b (scalarPhase j t) := by
  let hq : Code.Labelled b [.one j (phasePulse t)] := .cons h .nil
  let hf : Code.Labelled b [.one j notPulse] := .cons (.flip _) .nil
  exact hq.append ((hf.append hq).append hf.inverse)

def productPhase_labelled [DecidableEq W] (i j : W) (h : RationalWord b t) :
    Code.Labelled b (productPhase i j t) := by
  unfold productPhase
  split <;> exact .cons (labelPhase h) .nil

def squarePhase_labelled (w : ℕ) (h : RationalWord b t) :
    Code.Labelled (b+2*w) (squarePhase w t) := by
  apply sweep_labelled
  intro i
  apply sweep_labelled
  intro j
  exact productPhase_labelled i j (((h.mul (binary_place_labelled i.val)).mul
    (binary_place_labelled j.val)).mono (by omega))

def centeredSquare_labelled (j : Fin w) (ht : RationalWord b t) (ha : RationalWord d a) :
    Code.Labelled (b+2*w+2*d+1) (centeredSquare j t a) := by
  let h₂ : RationalWord 1 2 := (RationalWord.nat 2 (by decide)).congr (by norm_num)
  exact .append (.append ((squarePhase_labelled w ht).mono (by omega))
    ((wordPhase_labelled w (((negativeWord h₂).mul ht).mul ha)).mono (by omega)))
    (scalarPhase_labelled j (labelPhase ((ht.mul ((ha.mul ha).congr (pow_two _).symm)).mono (by omega))))

def Free.circuit_labelled {m : ℕ} (n g : ℕ) (W : Type) (hm : 1 ≤ m) (ht : RationalWord b t) :
    Code.Labelled (b+4*Nat.clog 2 (2*m+1)+1) (circuit n g W hm t) := by
  apply sweep_labelled
  intro i
  have h : m ≤ 2^Nat.clog 2 (2*m+1) :=
    (show m ≤ 2*m+1 by omega).trans (Nat.le_pow_clog (by decide) _)
  exact ((centeredSquare_labelled (first hm) ht (RationalWord.nat _ h)).onWires _).mono (by omega)

namespace Reflection

def reflect_labelled (I : Type) [Fintype I] [Address I] : Code.Labelled 1 (reflect I) := by
  let hs := Borrow.scan_labelled (0 : Word (Fintype.card I)) (Fintype.card I)
  exact ((hs.append (.cons (.sign _) .nil)).append hs.inverse).onWires _

def opposite_labelled (I : Type) [Fintype I] [Address I] : Code.Labelled 1 (opposite I) :=
  (reflect_labelled I).append (scalarPhase_labelled _ (.sign _))

end Reflection

end CoulombDynamics.Workspace
