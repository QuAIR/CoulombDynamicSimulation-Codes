module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.ReverseWires

/-!
# One forward circuit suffices for reversible verification

The return candidate complements two sets of direction wires, runs the
same forward circuit, and restores the wires. A separate legality check
on arbitrary invalid encodings is unnecessary.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Workspace

structure Scheme (I : Type) [Fintype I] [Address I] [DecidableEq I] (b : ℕ) where
  move : Network I I
  allow : Network I Unit
  angle : Network I (Signed b)

namespace Scheme

variable {I : Type} [Fintype I] [Address I] [DecidableEq I] {b s q : ℕ} (A : Scheme I b)

def check (s : ℕ) (r : I → Bool) : Checked I b where
  forward := A.move
  backward := ((Mask.network r).thenNet A.move).thenNet (Mask.network r)
  allow := A.allow
  angle := A.angle
  step := unitError s

def cost (n b t : ℕ) :=
  9 * t + 6 * n * (6 + n + 3) + 54 * n^2 + 383 * n + b + 70

theorem check_cost (r : I → Bool) (s : ℕ) {t : ℕ}
    (hm : A.move.size ≤ t) (ha : A.allow.size ≤ t) (hp : A.angle.size ≤ t) :
    (A.check s r).budget ≤ cost (Fintype.card I) b t := by
  simp only [Checked.budget,check,Partial.bound,Network.size_thenNet,cost]
  have h := Mask.size r
  rw [mul_assoc 6]
  omega

variable {ι α : Type*} {K : Channel ι α}
    (P : Prediction K s q) (E : ι × (Fin (2^s) × α) ↪ Bits I)

theorem compiles (r : I → Bool) (f : α → α) (hf : Function.Involutive f)
    (hk : K.Retraces f)
    (hr : ∀ x j a, Mask.act r (E (x,j,a)) = E (x,j,f a))
    (hm : ∀ x j a, K.amp (x,a) ≠ 0 →
      A.move.run (E (x,j,a)) = E ((K.forward (x,a)).1,j,(K.forward (x,a)).2))
    (hc : ∀ x, A.move.run (E x) ∈ Set.range E)
    (ha : ∀ x (j : Fin (2^s)) a, A.allow.run (E (x,j,a)) () = 1 ↔
      j.val < (P.amplitude (x,a)).count s)
    (hp : ∀ x (j : Fin (2^s)) a, j.val < (P.amplitude (x,a)).count s →
      signedValue (A.angle.run (E (x,j,a))) = (P.amplitude (x,a)).phaseCode s) :
    (A.check s r).Compiles E P.tickets.channel := by
  apply P.compiles _ E rfl ha _ _ _ hp
  · intro x j a h
    exact hm _ _ _ (P.nonzero _ ((Nat.zero_le _).trans_lt h))
  · intro x j a h
    have hk' := P.nonzero (x,a) ((Nat.zero_le _).trans_lt h)
    obtain ⟨hg,he⟩ := hk x a (K.forward (x,a)).1 (K.forward (x,a)).2 hk' rfl
    simp only [check,Network.run_thenNet,Mask.run,Tickets.channel_forward,hr]
    rw [hm _ _ _ hg,hr,he]
    simp only [hf a]
  · rintro ⟨x,j,a⟩
    simp only [check,Network.run_thenNet,Mask.run,hr]
    obtain ⟨⟨y,i,v⟩,he⟩ := hc (x,j,f a)
    rw [← he,hr]
    exact Set.mem_range_self _

end Scheme
end CoulombDynamics.Leaf
