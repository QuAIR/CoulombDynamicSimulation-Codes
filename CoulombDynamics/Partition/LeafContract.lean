module

public import CoulombDynamics.Partition.Restore

/-!
# A single gate table for all small intervals

The tree uses the same padded gate table for every length, address
order and inherited denominator. Only the all-zero disabled input is
needed, since an unused leaf window is never written.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Window

open ColorWord Model Execution
open scoped Matrix.Norms.L2Operator Classical

variable {n m g N w Q P : ℕ} {σ V : Type} {ξ T ε : ℝ}
  {D : System n m g N w σ V} {p : Span V}

theorem Span.small (p : Span V) (h : ¬p.internal N Q) : p.slots N < leafWidth Q := by
  rw [Span.slots, Nat.div_lt_iff_lt_mul p.positive, leafWidth]
  rw [Span.internal] at h
  have ht : 2*N < 2*(64*Q*maxColors Q*p.den) := Nat.mul_lt_mul_of_pos_left (by omega) (by decide)
  exact ht.trans_eq (by ring)

theorem Span.slots_le (p : Span V) (N : ℕ) : p.slots N ≤ 2*N := Nat.div_le_self _ _

theorem Span.large_iff (p : Span V) (N Q : ℕ) :
    p.internal N Q ↔ leafWidth Q ≤ p.slots N := by
  rw [Span.slots, Nat.le_div_iff_mul_le p.positive, Span.internal, leafWidth,
    show 128 * Q * maxColors Q * p.den = 2 * (64 * Q * maxColors Q * p.den) by ring]
  omega

abbrev LeafBus (Q w m g : ℕ) := Array (leafWidth Q) w m g

variable {A : Type} [Fintype A] [DecidableEq A]

def System.leafInput (D : System n m g N w σ V) (p : Span V) (A : Type)
    (h : p.count ≤ p.slots N) (hs : ¬p.internal N Q) :
    D.Data p ↪ Bits (LeafBus Q w m g ⊕ A) :=
  (D.encodeAt p h (p.small hs).le).trans (pad _ A)

structure Ready (D : System n m g N w σ V) (Q P : ℕ) (ξ T ε : ℝ)
    (q : Program (LeafBus Q w m g ⊕ A)) : Prop where
  idle : Sends q 0 0
  solve : ∀ (p : Span V) (h : D.Valid p Q P ξ T) (hs : ¬p.internal N Q),
    ‖Program.eval q * encode (D.leafInput p A h.fits hs) -
      encode (D.leafInput p A h.fits hs) * D.target p T‖ ≤ ε

end CoulombDynamics.Partition.Window
