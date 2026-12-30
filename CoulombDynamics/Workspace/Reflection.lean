module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Borrow.Prefix
public import CoulombDynamics.Workspace.Quadratic

/-!
# Two sign conventions for the clean all-zero reflection

The equality flags are produced and uncomputed exactly once. The extra
phase on either bit value distinguishes the two reflection conventions.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Reflection

open Execution Borrow Function.Embedding

variable {I : Type} [Fintype I] [Address I] {w : ℕ}

def numeric (w : ℕ) : Code (CheckWires w) :=
  let p := scan (0 : Word w) w
  p ++ [.one (.inr (Fin.last w)) (phasePulse Real.pi)] ++ Code.inverse p

@[simp] theorem length_numeric (w : ℕ) : (numeric w).length = 10*w+3 := by
  simp only [numeric, List.length_append, List.length_singleton, Code.length_inverse,
    scan_length _ le_rfl]
  omega

@[simp] theorem cis_pi : cis Real.pi = -1 := Complex.exp_pi_mul_I

theorem numeric_sends (x : Word w) :
    SendsPhase (Code.compile (numeric w)) (Sum.elim x 0) (Sum.elim x 0)
      (if x = 0 then -1 else 1) := by
  have h := scan_moves (0 : Word w) x le_rfl
  have hp := Phases.compute h (single_angle (.inr (Fin.last w)) Real.pi _)
  have he : cis (Real.pi * (flags 0 x w (Fin.last w)).val) =
      (if x = 0 then -1 else 1) := by
    simp only [← flag_last 0 x]
    generalize flags 0 x w (Fin.last w) = b
    fin_cases b <;> simp
  rw [← he]
  exact hp

def names (I : Type) [Fintype I] [Address I] : CheckWires (Fintype.card I) ↪
    (I ⊕ Fin (Fintype.card I+1)) :=
  sumMap (Address.number I).symm.toEmbedding (Function.Embedding.refl _)

def reflect (I : Type) [Fintype I] [Address I] : Code (I ⊕ Fin (Fintype.card I + 1)) :=
  Code.onWires (names I) (numeric _)

def opposite (I : Type) [Fintype I] [Address I] : Code (I ⊕ Fin (Fintype.card I + 1)) :=
  reflect I ++ scalarPhase (.inr 0) Real.pi

@[simp] theorem length_reflect (I : Type) [Fintype I] [Address I] :
    (reflect I).length = 10*Fintype.card I+3 := by simp [reflect]

@[simp] theorem length_opposite (I : Type) [Fintype I] [Address I] :
    (opposite I).length = 10*Fintype.card I+7 := by simp [opposite]

variable [DecidableEq I]

theorem reflect_sends (x : Bits I) :
    SendsPhase (Code.compile (reflect I)) (Sum.elim x 0) (Sum.elim x 0)
      (if x = 0 then -1 else 1) := by
  let y := x ∘ (Address.number I).symm
  have he : y = 0 ↔ x = 0 := by
    refine ⟨fun h => ?_,by intro h; simp [y,h]⟩
    funext i
    simpa [y] using congrFun h (Address.number I i)
  rw [reflect, Code.compile_onWires]
  apply SendsPhase.onWires _ _ rfl
  have ht := numeric_sends y
  simp only [he] at ht
  convert ht using 1 <;> funext j <;> cases j <;> rfl

theorem opposite_sends (x : Bits I) :
    SendsPhase (Code.compile (opposite I)) (Sum.elim x 0) (Sum.elim x 0)
      (-(if x = 0 then -1 else 1)) := by
  have h := phases_scalarPhase (Sum.elim x (0 : Word (Fintype.card I+1))) (.inr 0) Real.pi
  rw [Phases,cis_pi] at h
  rw [opposite,Code.compile_append]
  simpa only [mul_neg_one] using (reflect_sends x).append h

end CoulombDynamics.Workspace.Reflection
