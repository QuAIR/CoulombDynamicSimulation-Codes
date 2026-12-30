module

public import CoulombDynamics.Partition.Prefix
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
# Error of an actual call tree

An interface specifies the subspace where a child starts with clean scratch.
The embedding can carry all parent controls and an entangled reference.
The local residual is evaluated with exact children, and its recursive sum is
computed from the program itself.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open Execution
open scoped Matrix Matrix.Norms.L2Operator

variable {W : Type} [Fintype W] [DecidableEq W]

/-- Purely geometric interface. An exact ambient unitary restricts to a
unitary on the clean input subspace. -/
structure Interface (W : Type) [Fintype W] [DecidableEq W] where
  data : Type
  [finite : Fintype data]
  [eq : DecidableEq data]
  embed : Matrix (Bits W) data ℂ
  ideal : Operator W
  action : Matrix data data ℂ
  embedding : embedᴴ * embed = 1
  ambient : idealᴴ * ideal = 1
  unitary : actionᴴ * action = 1
  clean : ideal * embed = embed * action

attribute [instance] Interface.finite Interface.eq

namespace Interface

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Factor through the clean embedding on the *ideal* prefix. -/
def accepts (D : Interface W) (P : Matrix (Bits W) ι ℂ) : Prop :=
  ∃ X : Matrix D.data ι ℂ, Xᴴ * X = 1 ∧ P = D.embed * X

def error (D : Interface W) (A : Timed W) : ℝ :=
  ‖Program.eval A.gates * D.embed - D.ideal * D.embed‖

theorem adjoint_clean (D : Interface W) :
    D.idealᴴ * D.embed = D.embed * D.actionᴴ := by
  have ha : D.action * D.actionᴴ = 1 := mul_eq_one_comm.mp D.unitary
  calc
    _ = D.idealᴴ * (D.embed * (D.action * D.actionᴴ)) := by rw [ha, Matrix.mul_one]
    _ = _ := by
      rw [← Matrix.mul_assoc D.embed, ← D.clean, ← Matrix.mul_assoc D.idealᴴ,
        ← Matrix.mul_assoc D.idealᴴ, D.ambient, Matrix.one_mul]

theorem forward (D : Interface W) (A : Timed W) (P : Matrix (Bits W) ι ℂ)
    (h : D.accepts P) :
    ‖Program.eval A.gates * P - D.ideal * P‖ ≤ D.error A := by
  obtain ⟨X, hx, rfl⟩ := h
  rw [← Matrix.mul_assoc D.ideal, D.clean, Matrix.mul_assoc D.embed]
  exact restrict_clean_error _ _ _ X hx (by rw [error, D.clean])

theorem inverse (D : Interface W) (A : Timed W) (P : Matrix (Bits W) ι ℂ)
    (h : D.accepts P) :
    ‖(Program.eval A.gates)ᴴ * P - D.idealᴴ * P‖ ≤ D.error A := by
  obtain ⟨X, hx, rfl⟩ := h
  rw [← Matrix.mul_assoc D.idealᴴ, D.adjoint_clean, Matrix.mul_assoc D.embed]
  refine restrict_clean_error _ _ _ X hx ?_
  rw [inverse_clean_error _ _ _ (Program.unitary A.gates).1 D.unitary, error, D.clean]

end Interface

namespace TreeCode

variable (C : TreeCode W) (D : Path → Schedule → Interface W)

/-- In each positive-width split the three exact child inputs have zero
child scratch. There is no condition on a prefix containing a numerical error. -/
def aligned : Path → Schedule → Prop
  | _, .terminal _ => True
  | p, .split S F I =>
    let E := (D p (.split S F I)).embed
    let U := D (.forward :: p) F
    let V := D (.inverse :: p) I
    let stage := C.split p S
    (0 < S →
      U.accepts (stage.prefix₁ E) ∧
      V.accepts (stage.prefix₂ E U.ideal) ∧
      U.accepts (stage.prefix₃ E U.ideal V.ideal)) ∧
      aligned (.forward :: p) F ∧ aligned (.inverse :: p) I

/-- Local error when a node's three child calls are exact. -/
def residual (p : Path) (A : Schedule) : ℝ :=
  let X := D p A
  match A with
  | .terminal _ => X.error (C.compile p A)
  | .split S F I =>
    if S = 0 then X.error .idle else
      ‖(C.split p S).exactChildren X.embed (D (.forward :: p) F).ideal
        (D (.inverse :: p) I).ideal - X.ideal * X.embed‖

theorem residual_nonneg (p : Path) (A : Schedule) : 0 ≤ C.residual D p A := by
  cases A with
  | terminal => exact norm_nonneg _
  | split =>
    simp only [residual]
    split <;> exact norm_nonneg _

/-- Sum the actual residuals with the multiplicities of child calls. -/
def errorSum : Path → Schedule → ℝ
  | p, .terminal S => C.residual D p (.terminal S)
  | p, .split S F I => C.residual D p (.split S F I) +
      2 * errorSum (.forward :: p) F + errorSum (.inverse :: p) I

def largestResidual : Path → Schedule → ℝ
  | p, .terminal S => C.residual D p (.terminal S)
  | p, .split S F I => max (C.residual D p (.split S F I))
      (max (largestResidual (.forward :: p) F) (largestResidual (.inverse :: p) I))

theorem errorSum_nonneg (p : Path) (A : Schedule) : 0 ≤ C.errorSum D p A := by
  induction A generalizing p with
  | terminal => exact C.residual_nonneg D p _
  | split S F I ihf ihi =>
    rw [errorSum]
    exact add_nonneg (add_nonneg (C.residual_nonneg D _ _)
      (mul_nonneg (by norm_num) (ihf _))) (ihi _)

theorem errorSum_le (p : Path) (A : Schedule) {η : ℝ} (h : C.largestResidual D p A ≤ η) :
    C.errorSum D p A ≤ (A.visits : ℝ) * η := by
  induction A generalizing p with
  | terminal =>
    rw [Schedule.visits, Nat.cast_one, one_mul]
    exact h
  | split S F I ihf ihi =>
    rw [largestResidual, max_le_iff, max_le_iff] at h
    rw [errorSum, Schedule.visits]
    push_cast
    linarith [ihf _ h.2.1, ihi _ h.2.2, h.1]

theorem compile_error (p : Path) (A : Schedule) (h : C.aligned D p A) :
    (D p A).error (C.compile p A) ≤ C.errorSum D p A := by
  induction A generalizing p with
  | terminal => exact le_rfl
  | split S F I ihf ihi =>
    rw [aligned] at h
    obtain ⟨hfit, hf, hi⟩ := h
    have hf' := ihf _ hf
    have hi' := ihi _ hi
    rw [errorSum]
    by_cases hs : S = 0
    · subst S
      simp only [compile, ite_true, residual]
      linarith [C.errorSum_nonneg D (.forward :: p) F, C.errorSum_nonneg D (.inverse :: p) I]
    obtain ⟨h1, h2, h3⟩ := hfit (Nat.pos_of_ne_zero hs)
    let U := D (.forward :: p) F
    let V := D (.inverse :: p) I
    let f := C.compile (.forward :: p) F
    let i := C.compile (.inverse :: p) I
    let X := D p (.split S F I)
    rw [compile_split _ _ _ _ _ (Nat.pos_of_ne_zero hs)]
    have hlocal := (C.split p S).fill_error_distinct f i U.ideal V.ideal X.embed
      (X.ideal * X.embed) (U.error f) (V.error i) (C.residual D p (.split S F I))
      (U.forward f _ h1) (V.inverse i _ h2) (U.forward f _ h3)
      (by simp only [residual, ite_eq_right hs]; exact le_rfl)
    refine hlocal.trans ?_
    change U.error f ≤ _ at hf'
    change V.error i ≤ _ at hi'
    linarith

/-- The common local-error version counts whole batches, also in inverse calls. -/
theorem compile_error_le (p : Path) (A : Schedule) (h : C.aligned D p A) {η : ℝ}
    (he : C.largestResidual D p A ≤ η) :
    (D p A).error (C.compile p A) ≤ (A.visits : ℝ) * η :=
  (C.compile_error D p A h).trans (C.errorSum_le D p A he)

end TreeCode

end CoulombDynamics.Partition
