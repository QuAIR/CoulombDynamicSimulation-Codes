module

public import CoulombDynamics.Workspace.PhaseWord

/-!
# Quadratic phases without auxiliary registers

The constant term matters for controlled time evolution. It is implemented
on a data wire in both branches of its computational basis.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution Borrow

variable {W : Type} {w : ℕ}

def scalarPhase (j : W) (t : ℝ) : Code W :=
  let q : Code W := [.one j (phasePulse t)]
  let f : Code W := [.one j notPulse]
  q ++ (f ++ q ++ Code.inverse f)

@[simp] theorem length_scalarPhase (j : W) (t : ℝ) : (scalarPhase j t).length = 4 := by
  simp [scalarPhase]

theorem phases_scalarPhase [Fintype W] [DecidableEq W] (x : Bits W) (j : W) (t : ℝ) :
    Phases (scalarPhase j t) x t := by
  have hm := Moves.single (t:=j) (x:=x)
  have h := (single_angle j t x).append (Phases.compute hm (single_angle j t _))
  unfold scalarPhase
  convert h using 1
  rw [Function.update_self]
  generalize x j = b
  fin_cases b <;> simp [flipBit]

variable [DecidableEq W]

def productPhase (i j : W) (t : ℝ) : Code W :=
  if h : i = j then [.one i (phasePulse t)] else [.two i j h 1 (phasePulse t)]

@[simp] theorem length_productPhase (i j : W) (t : ℝ) :
    (productPhase i j t).length = 1 := by
  unfold productPhase
  split <;> rfl

theorem phases_productPhase [Fintype W] (x : Bits W) (i j : W) (t : ℝ) :
    Phases (productPhase i j t) x (t * (x i).val * (x j).val) := by
  unfold productPhase
  split
  · subst j
    convert single_angle i t x using 1
    generalize x i = b
    fin_cases b <;> simp
  · rename_i he
    convert controlled_angle i j he 1 t x using 1
    generalize x j = b
    fin_cases b <;> simp

def squarePhase (w : ℕ) (t : ℝ) : Code (Fin w) :=
  sweep fun i => sweep fun j => productPhase i j (t * 2^i.val * 2^j.val)

@[simp] theorem length_squarePhase (w : ℕ) (t : ℝ) :
    (squarePhase w t).length = w^2 := by
  simp [squarePhase, length_sweep, pow_two]

theorem phases_squarePhase (x : Word w) (t : ℝ) :
    Phases (squarePhase w t) x (t * (value x:ℝ)^2) := by
  have h := Phases.sweep (fun i : Fin w => Phases.sweep
    (fun j : Fin w => phases_productPhase x i j (t * 2^i.val * 2^j.val)))
  unfold squarePhase
  convert h using 1
  rw [value_eq_sum, Nat.cast_sum, pow_two, Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  push_cast
  ring

def centeredSquare (j : Fin w) (t a : ℝ) : Code (Fin w) :=
  squarePhase w t ++ wordPhase w (-2*t*a) ++ scalarPhase j (t*a^2)

@[simp] theorem length_centeredSquare (j : Fin w) (t a : ℝ) :
    (centeredSquare j t a).length = w^2 + w + 4 := by simp [centeredSquare, add_assoc]

theorem phases_centeredSquare (x : Word w) (j : Fin w) (t a : ℝ) :
    Phases (centeredSquare j t a) x (t * ((value x:ℝ) - a)^2) := by
  unfold centeredSquare
  convert ((phases_squarePhase x t).append (phases_wordPhase x (-2*t*a))).append
    (phases_scalarPhase x j (t*a^2)) using 1
  ring

end CoulombDynamics.Workspace
