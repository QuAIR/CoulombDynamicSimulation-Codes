module

public import CoulombDynamics.Uniform.Stream.Tagged
public import CoulombDynamics.Uniform.Stream.Relabel

/-!
# Event access to the labelled generator

The implementation receives an event immediately after each cursor
lookup. No materialized event log is needed. Erasure commutes with
all dispatches, including those that only advance a loop cursor.
Consequently the event charge is identical before and after erasure.
-/

@[expose] public section
namespace CoulombDynamics.Uniform

open Stream.Cursor Execution

variable {α β γ : Type} {n r d : ℕ} {p : List α} {q : List β}

namespace Stream.Port

/-- Run with one callback per dispatch, including idle dispatches. -/
def pump (next : ℕ → Dispatch α) (receive : γ → Dispatch α → γ) : ℕ → ℕ → γ → γ × ℕ
  | 0, z, u => (u,z)
  | j+1, z, u =>
    if z = 0 then (u,0) else
    let a := next z
    pump next receive j a.bank (receive u a)

theorem pump_eq (B : ℕ) (s : Stream α) (receive : γ → Dispatch α → γ)
    (j k : ℕ) (u : γ) :
    pump (dispatch B s) receive j k u = serve B s receive j k u := by
  induction j generalizing k u with
  | zero => rfl
  | succ j ih => simp only [pump,serve,ih]

def relay {s : Stream α} (x : Port s) (B : ℕ) (receive : γ → Dispatch α → γ)
    (j : ℕ) (u : γ) := pump (x.read B) receive j 1 u

open Walk

variable (y : Walk n r d p) (x : Port y.code) (receive : γ → Dispatch α → γ) (u : γ)

theorem relay_eq (j : ℕ) :
    x.relay (radix n r) receive j u = y.send receive u j := by
  rw [relay,read_eq,pump_eq]
  rfl

theorem relay_full :
    x.relay (radix n r) receive (fuel n r) u = (y.events.foldl receive u,0) :=
  (relay_eq y x receive u _).trans (y.send_eq receive u)

theorem relay_bits (j : ℕ) :
    (x.relay (radix n r) receive j u).2 < 2^cursorBits n r d := by
  rw [relay_eq y]
  exact y.send_bank receive u j

end Stream.Port

namespace Walk

variable (x : Walk n r d p) (y : Walk n r d q) {f : α → β}

theorem erased_events (h : x.code.map f = y.code) :
    x.events.map (Dispatch.map f) = y.events := by
  rw [events,events,← reports_map,h]

theorem erased_word (h : x.code.map f = y.code) : p.map f = q :=
  (congrArg (List.map f) x.emit.symm).trans
    ((Stream.emit_map f x.code).symm.trans ((congrArg Stream.emit h).trans y.emit))

theorem erased_steps (h : x.code.map f = y.code) : x.activeSteps = y.activeSteps := by
  rw [← x.events_spec.2,← y.events_spec.2,← x.erased_events y h,List.length_map]

theorem erased_access (h : x.code.map f = y.code) :
    x.events.map Dispatch.access = y.events.map Dispatch.access := by
  rw [← x.erased_events y h,List.map_map]
  rfl

theorem erased_load (x : Walk n r r p) (y : Walk n r r q) (h : x.code.map f = y.code) :
    x.load = y.load := (load_equal (x:=x) (y:=y) h).symm

theorem account_erased {bits : ℕ} {bound : ℝ} (x : Walk n r r p) (y : Walk n r r q)
    (h : x.code.map f = y.code) (ha : y.Account bits bound) :
    x.Account bits bound := (account_iff (x:=x) (y:=y) h).mpr ha

end Walk
end CoulombDynamics.Uniform
