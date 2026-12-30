module

public import CoulombDynamics.Uniform.Stream.Port

/-!
# Feeding a consumer from the pointwise implementation

Repeated calls to the numerical access function exactly reproduce the
specified traversal, including its idle events and its termination time.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Stream.Port

open Cursor Walk

variable {α β : Type} {n r d : ℕ} {p : List α} {s : Stream α}

def pushAll (next : ℕ → Dispatch α) (consume : β → α → β) : ℕ → ℕ → β → β × ℕ
  | 0,k,u => (u,k)
  | j+1,k,u =>
    if k = 0 then (u,0) else
    let a := next k
    pushAll next consume j a.bank (push consume u a.out)

theorem pushAll_eq (B : ℕ) (s : Stream α) (consume : β → α → β)
    (j k : ℕ) (u : β) : pushAll (dispatch B s) consume j k u = drive B s consume j k u := by
  induction j generalizing k u with
  | zero => rfl
  | succ j ih => simp only [pushAll,drive,ih]

def run (x : Port s) (B : ℕ) (consume : β → α → β) (j : ℕ) (u : β) :=
  pushAll (x.read B) consume j 1 u

theorem run_eq (w : Walk n r d p) (x : Port w.code) (consume : β → α → β) (j : ℕ) (u : β) :
    x.run (radix n r) consume j u = w.feed consume j u := by
  rw [run,read_eq,pushAll_eq]
  rfl

theorem controller (w : Walk n r d p) (x : Port w.code) (consume : β → α → β) (u : β) :
    x.run (radix n r) consume (fuel n r) u = (p.foldl consume u,0) ∧
    w.activeSteps ≤ 2*((n+1)*r)+p.length ∧
    (∀ j, (x.run (radix n r) consume j u).2 ≠ 0 ↔ j < w.activeSteps) ∧
    (∀ j, (x.run (radix n r) consume j u).2 < 2^cursorBits n r d) ∧
    ∀ B rev j, Within d r (x.ask B rev j) := by
  refine ⟨(run_eq w x consume _ _).trans (w.feed_eq consume u),w.activeSteps_le,
    fun j => by rw [run_eq w x]; exact w.active_iff consume u j,
    fun j => by rw [run_eq w x]; exact w.feed_bank consume u j,?_⟩
  intro B rev j
  rw [x.correct]
  split
  · exact within_dispatch w.reverse.bound.fits _ _
  exact within_dispatch w.bound.fits _ _

end CoulombDynamics.Uniform.Stream.Port
