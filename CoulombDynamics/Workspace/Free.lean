module

public import CoulombDynamics.Workspace.Diagonal
public import CoulombDynamics.Workspace.Parallel

/-!
# Kinetic energy on the original binary momentum records
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Free

open Execution Model Matrix

open scoped Matrix.Norms.L2Operator

variable {n m g : ℕ} {W : Type}

abbrev Axes (n : ℕ) := Fin n × Fin 3
abbrev Line (m : ℕ) := FieldBits (2*m+1)

def wire (m g : ℕ) (W : Type) (a : Axes n) : Line m ↪ Wires n (RecordWires m g) W where
  toFun i := .inl (a.1, .inl (a.2,i))
  inj' := by intro i j h; simpa using h

theorem apart (m g : ℕ) (W : Type) (a b : Axes n) (h : a ≠ b) :
    Apart (wire m g W a) (wire m g W b) := by
  intro i j he
  simp [wire] at he
  exact h (Prod.ext he.1 he.2.1)

def first (hm : 1 ≤ m) : Line m := by
  have h : 0 < Nat.clog 2 (2*m+1) := by
    have hx := Nat.le_pow_clog (b:=2) (by decide) (2*m+1)
    by_contra! hn
    rw [show Nat.clog 2 (2*m+1) = 0 by omega, pow_zero] at hx
    omega
  exact ⟨0,h⟩

def circuit (n g : ℕ) (W : Type) (hm : 1 ≤ m) (t : ℝ) :
    Code (Wires n (RecordWires m g) W) :=
  sweep fun a : Axes n => Code.onWires (wire m g W a) (centeredSquare (first hm) t m)

def axisCost (m : ℕ) := (Nat.clog 2 (2*m+1))^2 + Nat.clog 2 (2*m+1) + 4

@[simp] theorem circuit_length (n g : ℕ) (W : Type) (hm : 1 ≤ m) (t : ℝ) :
    (circuit n g W hm t).length = n*3*axisCost m := by
  simp [circuit, length_sweep, Axes, axisCost]

theorem circuit_depth (n g : ℕ) (W : Type) [DecidableEq W] (hm : 1 ≤ m) (t : ℝ) :
    RunsIn (Code.compile (circuit n g W hm t)) (axisCost m) := by
  apply parallel_sweep (wire m g W) (fun _ : Axes n => centeredSquare (first hm) t m) _
    (apart _ _ _)
  intro a
  apply (RunsIn.sequential _).weaken
  simp [axisCost]

def weight (x : Config n m g) : ℝ := ∑ i, sq (idx (x i).1)

theorem weight_nonneg (x : Config n m g) : 0 ≤ weight x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem weight_le (x : Config n m g) : weight x ≤ n * (3 * (m:ℝ)^2) := by
  calc
    _ ≤ ∑ _ : Fin n, (3 * (m : ℝ)^2) := Finset.sum_le_sum (fun _ _ => sq_bound _)
    _ = _ := by simp

def matrix (t : ℝ) : Op n m g := diagonal fun x => cis (t * weight x)

def factor (p : Parameters) (t : ℝ) := -t * (2 * Real.pi ^ 2 / p.side ^ 2)

theorem matrix_factor (p : Parameters) (t : ℝ) :
    (matrix (factor p t) : Op n m g) = free p t := by
  rw [matrix, free_diagonal]
  congr 1
  funext x
  rw [cis, weight, Finset.mul_sum, Complex.ofReal_sum, Finset.sum_mul,
    Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [orbitalPhase, orbitalEnergy, factor]
  congr 1
  push_cast
  ring

variable [Fintype W] [DecidableEq W]

theorem circuit_phases (hm : 1 ≤ m) (t : ℝ) (x : Config n m g) :
    Phases (circuit n g W hm t) (legal n m g W x) (t * weight x) := by
  have h (a : Axes n) : Phases
      (Code.onWires (wire m g W a) (centeredSquare (first hm) t m))
      (legal n m g W x) (t * ((idx (x a.1).1 a.2:ℝ)^2)) := by
    apply Phases.onWires
    have hc := phases_centeredSquare (binaryCode (2*m+1) ((x a.1).1 a.2)) (first hm) t m
    rw [value_binaryCode] at hc
    unfold idx
    push_cast
    exact hc
  unfold circuit
  convert Phases.sweep h using 1
  rw [Fintype.sum_prod_type]
  simp only [weight, Model.sq, Finset.mul_sum]

theorem circuit_clean (n g : ℕ) (hm : 1 ≤ m) (t : ℝ) :
    Clean (legal n m g W) (fun _ => True) (Code.compile (circuit n g W hm t)) (matrix t) 0 :=
  phase_clean _ _ _ (circuit_phases hm t)

end CoulombDynamics.Workspace.Free
