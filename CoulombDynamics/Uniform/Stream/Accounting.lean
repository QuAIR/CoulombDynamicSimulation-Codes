module

public import CoulombDynamics.Uniform.Stream.Traffic
public import CoulombDynamics.Endpoints.Builder.Controller

/-!
# End-to-end bounds for the depth-first dispatcher

The combined charge includes the volume parameter, all nodes reached
even on empty branches, one delivery per dispatch and all node accesses,
child requests and local scans. Each delivery can be observed without
waiting for the next nonempty event.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Walk

open Execution Stream.Cursor FinalTime.Builder

variable {α : Type} {n r L : ℕ} {p : List α} {G A : ℝ} {f s : Overhead}

def load (x : Walk n r r p) :=
  (n+1) + x.code.visits + x.events.length + (x.events.map Dispatch.access).sum

def unitLoad (s : Overhead) : Overhead :=
  1 + s + s*(s+2) + s*(s+2)*(2*s+1+s)

theorem load_le (x : Walk n (s L) (s L) p) : x.load ≤ (n+1)*unitLoad s L := by
  have hl := x.events_spec.2.le.trans x.enough
  rw [fuel,Nat.mul_assoc] at hl
  change _ ≤ (n+1)*(1+s L+s L*(s L+2)+s L*(s L+2)*(2*s L+1+s L))
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add le_rfl x.bound.nodes) hl) x.total_access

/-- Time measured in calls to the stream interface. The bounds on
an individual event and the total work are intentionally separate. -/
structure Account (x : Walk n r r p) (bits : ℕ) (work : ℝ) : Prop where
  output : x.events.filterMap Dispatch.out = p
  length : x.events.length = 2*x.code.visits + p.length - 1
  per_event : ∀ a ∈ x.events, a.access ≤ 3*r+1
  combined : (x.load:ℝ) ≤ work
  complete : ∀ {β : Type} (receive : β → Dispatch α → β) (u : β),
    x.send receive u (fuel n r) = (x.events.foldl receive u,0)
  cursor : ∀ {β : Type} (receive : β → Dispatch α → β) (u : β) (j : ℕ),
    (x.send receive u j).2 < 2^bits
  gate_fold : ∀ {β : Type} (consume : β → α → β) (u : β),
    x.feed consume (fuel n r) u = (p.foldl consume u,0)

theorem account (x : Walk (volume n G) (s L) (s L) p) (hL : 1 ≤ L)
    (hn : n ≤ 2^FinalTime.gateExponent f L) (hg : G ≤ (2:ℝ)^FinalTime.gateExponent f L)
    (ha : ((volume n G + 1:ℕ):ℝ) * unitLoad s L ≤ A) :
    Account x (stackPrice f s L) A := by
  refine ⟨x.events_spec.1,x.events_spec.2,?_,?_,x.send_eq,?_,x.feed_eq⟩
  · intro a h
    exact (x.one_event a h).access.trans (by omega)
  · exact le_trans (by exact_mod_cast x.load_le) ha
  intro β receive u j
  exact (x.send_bank receive u j).trans_le
    (Nat.pow_le_pow_right (by decide) (stack_bound s hL hn hg))

def Streamed (p : List α) (n r bits : ℕ) (work : ℝ) : Prop :=
  ∃ x : Walk n r r p, Account x bits work

def price (f s : Overhead) : Overhead := (f+2)*unitLoad s

theorem amortize {X : ℝ} (hn : 1 ≤ n) (hx : (n:ℝ) ≤ X)
    (hg : G = (f L:ℝ) * X) (s : Overhead) :
    ((volume n G+1:ℕ):ℝ) * unitLoad s L ≤ (price f s L:ℝ) * X := by
  have h₁ : (1:ℝ) ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ : 0 ≤ G := by rw [hg]; exact mul_nonneg (by positivity) (by linarith)
  have h := Nat.floor_le h₀
  have hv : ((volume n G+1:ℕ):ℝ) ≤ ((f L:ℝ)+2)*X := by
    rw [volume]
    push_cast
    rw [add_mul,← hg]
    linarith
  exact (mul_le_mul_of_nonneg_right hv (Nat.cast_nonneg (unitLoad s L))).trans_eq (by
    change _ = (((f L+2)*unitLoad s L:ℕ):ℝ) * X
    push_cast
    ring)

end CoulombDynamics.Uniform.Walk
