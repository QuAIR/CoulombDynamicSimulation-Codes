module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Bennett
public import CoulombDynamics.Workspace.Signed

/-!
# Phase accumulation on computational basis columns
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution Borrow Matrix

variable {W U : Type}

def cis (t : ℝ) : ℂ := Complex.exp ((t:ℂ) * Complex.I)

@[simp] theorem cis_zero : cis 0 = 1 := by simp [cis]

theorem cis_add (s t : ℝ) : cis (s+t) = cis s * cis t := by
  simp [cis, add_mul, Complex.exp_add]

@[simp] theorem norm_cis (t : ℝ) : ‖cis t‖ = 1 := by simp [cis]

variable [Fintype W] [DecidableEq W]

def Phases (p : Code W) (x : Bits W) (t : ℝ) : Prop :=
  SendsPhase (Code.compile p) x x (cis t)

theorem Phases.eval {p : Code W} {x : Bits W} {t : ℝ} (h : Phases p x t) :
    Code.eval p *ᵥ ket x = cis t • ket x := h

@[simp] theorem Phases.nil (x : Bits W) : Phases [] x 0 := by
  simp [Phases, SendsPhase]

theorem Phases.append {p q : Code W} {x : Bits W} {s t : ℝ}
    (hp : Phases p x s) (hq : Phases q x t) :
    Phases (p ++ q) x (s+t) := by
  rw [Phases, cis_add, Code.compile_append]
  exact SendsPhase.append hp hq

theorem Phases.onWires [Fintype U] [DecidableEq U] (e : U ↪ W)
    {p : Code U} {x : Bits W} {t : ℝ} (h : Phases p (x ∘ e) t) :
    Phases (Code.onWires e p) x t := by
  rw [Phases, Code.compile_onWires]
  exact SendsPhase.onWires _ h rfl

theorem Phases.compute {p q : Code W} {x y : Bits W} {t : ℝ}
    (h : Moves p x y) (e : Phases q y t) :
    Phases (p ++ q ++ Code.inverse p) x t := by
  have ha := Sends.phase (p:=Code.compile p) h
  have hb := Sends.phase (p:=Code.compile (Code.inverse p)) h.inverse
  simpa only [Phases, Code.compile_append, one_mul, mul_one] using
    (ha.append (show SendsPhase _ _ _ _ from e)).append hb

theorem single_angle (j : W) (t : ℝ) (x : Bits W) :
    Phases [.one j (phasePulse t)] x (t * (x j).val) := by
  have h := unary_phase j t x
  unfold Phases cis
  generalize x j = a at h ⊢
  fin_cases a <;> simpa using! h

theorem controlled_angle (j c : W) (hj : j ≠ c) (b : Bit) (t : ℝ) (x : Bits W) :
    Phases [.two j c hj b (phasePulse t)] x (if x c = b then t * (x j).val else 0) := by
  change Program.eval [binary j c hj b (phasePulse t)] *ᵥ ket x = _
  rw [Program.eval_singleton]
  funext y
  rw [binary_mulVec, whenBit, Pi.smul_apply, smul_eq_mul]
  by_cases hy : y c = b
  · rw [ite_eq_left hy, phasePulse_matrix, mulVec_diagonal, line_self, ket_apply]
    by_cases he : y = x
    · subst y
      rw [ite_eq_left hy]
      generalize x j = a
      fin_cases a <;> simp [cis]
    · simp [he]
  · rw [ite_eq_right hy, one_mulVec, line_self, ket_apply]
    by_cases he : y = x
    · subst y
      simp [hy]
    · simp [he]

section

variable {α : Type}

def sequential (p : α → Code W) (l : List α) : Code W := l.flatMap p

theorem Phases.sequential {p : α → Code W} {x : Bits W} {t : α → ℝ}
    (h : ∀ a, Phases (p a) x (t a)) (l : List α) :
    Phases (Workspace.sequential p l) x (l.map t).sum := by
  induction l with
  | nil => exact .nil _
  | cons a l ih =>
    rw [Workspace.sequential, List.flatMap_cons, List.map_cons, List.sum_cons]
    exact (h a).append ih

variable [Fintype α] [Address α]

def sweep (p : α → Code W) : Code W := sequential p (Address.entries _)

omit [Fintype W] [DecidableEq W] in
theorem sweep_printable {w : ℕ} (p : α → Code W) (h : ∀ i, Code.Printable w (p i)) :
    Code.Printable w (sweep p) := .flatMap _ h

def sweep_labelled {w : ℕ} (p : α → Code W) (h : ∀ i, Code.Labelled w (p i)) :
    Code.Labelled w (sweep p) := .flatMap _ h

theorem Phases.sweep {p : α → Code W} {x : Bits W} {t : α → ℝ}
    (h : ∀ a, Phases (p a) x (t a)) :
    Phases (Workspace.sweep p) x (∑ a, t a) := by
  simpa [Workspace.sweep] using Phases.sequential h (Address.entries _)

omit [Fintype W] [DecidableEq W] in
theorem length_sweep (p : α → Code W) :
    (sweep p).length = ∑ a, (p a).length := by
  simp [sweep, sequential, List.length_flatMap]

end
end CoulombDynamics.Workspace
