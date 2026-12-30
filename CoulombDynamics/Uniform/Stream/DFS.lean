module

public import CoulombDynamics.Uniform.Stream.Consumer

/-!
# A streaming controller for a certified walk

The input consists of a stream and its numeric bounds. Fuel and word
width are chosen without inspecting the expanded program. The exact
count of active steps is an amortized bound, including chains of empty
calls. Each single step has a separate worst-case bound.
-/

@[expose] public section

namespace CoulombDynamics.Uniform.Walk

open Stream.Cursor

variable {α β : Type} {n r d : ℕ} {p : List α}

def digitBits (n r : ℕ) := Nat.clog 2 (n+1) + Nat.clog 2 (r+4)

def cursorBits (n r d : ℕ) := digitBits n r * (d+1)

def radix (n r : ℕ) := 2^digitBits n r

def fuel (n r : ℕ) := ((n+1)*r)*(r+2)

theorem radix_gt (n r : ℕ) : (n+1)*r+2+1 < radix n r := by
  rw [radix,digitBits,pow_add]
  refine lt_of_lt_of_le ?_ (Nat.mul_le_mul (Nat.le_pow_clog (b:=2) (by decide) (n+1))
    (Nat.le_pow_clog (b:=2) (by decide) (r+4)))
  nlinarith

theorem digitBits_le {a b : ℕ} (ha : n+1 ≤ 2^a) (hb : r+4 ≤ 2^b) :
    digitBits n r ≤ a+b :=
  Nat.add_le_add (Nat.clog_le_of_le_pow ha) (Nat.clog_le_of_le_pow hb)

theorem digitBits_linear {a : ℕ} (ha : n ≤ 2^a) :
    digitBits n r ≤ a+1+(r+4) := by
  refine digitBits_le ?_ Nat.lt_two_pow_self.le
  rw [pow_succ]
  have := Nat.two_pow_pos a
  omega

variable (x : Walk n r d p)

def feed (consume : β → α → β) (j : ℕ) (u : β) :=
  drive (radix n r) x.code consume j 1 u

/-- Used only in the specification of the running time. -/
def activeSteps := 2*x.code.visits + p.length - 1

theorem traversal :
    Journey x.code ((n+1)*r+2) (d+1) [0] [] x.activeSteps p := by
  have hr : r ≤ (n+1)*r := Nat.le_mul_of_pos_left _ (Nat.succ_pos _)
  have h := complete x.bound (Nat.le_trans hr (Nat.le_add_right _ 2))
    (Nat.le_add_right _ _) (by omega)
  unfold Complete bill at h
  rwa [x.emit] at h

theorem activeSteps_le : x.activeSteps ≤ 2*((n+1)*r)+p.length := by
  have := x.bound.nodes
  unfold activeSteps
  omega

theorem enough : x.activeSteps ≤ fuel n r := by
  have h := x.bound.length
  rw [x.emit] at h
  exact x.activeSteps_le.trans (by rw [fuel,Nat.mul_add]; omega)

theorem feed_eq (consume : β → α → β) (u : β) :
    x.feed consume (fuel n r) u = (p.foldl consume u,0) := by
  simpa only [pack,Nat.mul_zero,Nat.add_zero,feed] using
    Journey.run consume x.traversal rfl (radix_gt n r) x.enough u

theorem active_iff (consume : β → α → β) (u : β) (j : ℕ) :
    (x.feed consume j u).2 ≠ 0 ↔ j < x.activeSteps := by
  constructor
  · intro h
    by_contra! hj
    have e := Journey.run consume x.traversal rfl (radix_gt n r) hj u
    simp only [pack,Nat.mul_zero,Nat.add_zero] at e
    exact h (congrArg Prod.snd e)
  intro hj
  simpa only [pack,Nat.mul_zero,Nat.add_zero,feed] using
    Journey.active consume x.traversal (radix_gt n r) hj u

theorem feed_bank (consume : β → α → β) (u : β) (j : ℕ) :
    (x.feed consume j u).2 < 2^cursorBits n r d := by
  rw [cursorBits,pow_mul]
  simpa only [pack,Nat.mul_zero,Nat.add_zero,feed,radix] using
    Journey.bank consume x.traversal rfl (radix_gt n r) j u

theorem per_dispatch (a : ℕ) :
    Within d r (dispatch (radix n r) x.code a) :=
  within_dispatch x.bound.fits _ _

theorem controller (consume : β → α → β) (u : β) :
    x.feed consume (fuel n r) u = (p.foldl consume u,0) ∧
    x.activeSteps ≤ 2*((n+1)*r)+p.length ∧
    (∀ j, (x.feed consume j u).2 ≠ 0 ↔ j < x.activeSteps) ∧
    (∀ j, (x.feed consume j u).2 < 2^cursorBits n r d) ∧
    ∀ a, Within d r (dispatch (radix n r) x.code a) :=
  ⟨x.feed_eq consume u,x.activeSteps_le,x.active_iff consume u,x.feed_bank consume u,
    x.per_dispatch⟩

end CoulombDynamics.Uniform.Walk
