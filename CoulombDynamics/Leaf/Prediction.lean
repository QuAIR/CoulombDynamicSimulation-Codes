module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Contraction
public import CoulombDynamics.Leaf.Compile

/-!
# From polar paths to reversible checks

Both candidate maps must agree on branches with positive tickets. On
other legal inputs the reverse candidate need only stay within the legal
encoding. The round-trip test rules out entry from invalid inputs.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Frame CoulombDynamics.Workspace
open CoulombDynamics.Model

structure Prediction {ι α : Type*} (K : Channel ι α) (s q : ℕ) where
  amplitude : ι × α → Polar
  models : ∀ x, (amplitude x).Models s q (K.amp x)

namespace Prediction

variable {ι α : Type*} {K : Channel ι α} {s q Q : ℕ} (P : Prediction K s q)

theorem nonzero (x : ι × α) (h : 0 < (P.amplitude x).count s) : K.amp x ≠ 0 := by
  intro hz
  have he := P.models x
  rw [hz] at he
  simp [Polar.count,Grid.cut,he.zero] at h

def tickets : Tickets K (2^s) where
  count x := (P.amplitude x).count s
  angle x := (P.amplitude x).dyadicAngle s
  fits x := Grid.cut_le _ (by
    rw [← Polar.norm_value]
    exact (P.models x).bound (K.bound _))
  legal x hx := K.inverse x (P.nonzero x hx)

theorem accurate (P : Prediction K (Q+q+8) q) (x : ι × α) :
    ‖P.tickets.value x - K.amp x‖ ≤ unitError (Q+4) :=
  (P.models x).accurate (K.bound x)

variable {I : Type} [Fintype I] [Address I] [DecidableEq I] {w : ℕ}
  (A : Checked I w) (E : ι × (Fin (2^s) × α) ↪ Bits I)

theorem admitted (x : ι) (j : Fin (2^s)) (a : α) :
    P.tickets.channel.amp (x,j,a) ≠ 0 ↔ j.val < (P.amplitude (x,a)).count s := by
  rw [Tickets.channel_amp]
  have hn : cis (P.tickets.angle (x,a)) ≠ 0 := Complex.exp_ne_zero _
  split
  · exact iff_of_true hn (by assumption)
  · exact iff_of_false (not_not.mpr rfl) (by assumption)

theorem compiles
    (hs : A.step = unitError s)
    (ha : ∀ x (j : Fin (2^s)) a, A.allow.run (E (x,j,a)) () = 1 ↔
      j.val < (P.amplitude (x,a)).count s)
    (hf : ∀ x (j : Fin (2^s)) a, j.val < (P.amplitude (x,a)).count s →
      A.forward.run (E (x,j,a)) = E (P.tickets.channel.forward (x,j,a)))
    (hg : ∀ x (j : Fin (2^s)) a, j.val < (P.amplitude (x,a)).count s →
      A.backward.run (E (P.tickets.channel.forward (x,j,a))) = E (x,j,a))
    (hc : ∀ x, A.backward.run (E x) ∈ Set.range E)
    (hp : ∀ x (j : Fin (2^s)) a, j.val < (P.amplitude (x,a)).count s →
      signedValue (A.angle.run (E (x,j,a))) = (P.amplitude (x,a)).phaseCode s) :
    A.Compiles E P.tickets.channel := by
  constructor
  · rintro ⟨x,j,a⟩
    rw [P.admitted,ha]
  · rintro ⟨x,j,a⟩ h
    exact hf _ _ _ ((P.admitted _ _ _).mp h)
  · rintro ⟨x,j,a⟩ h
    exact hg _ _ _ ((P.admitted _ _ _).mp h)
  · rintro ⟨x,j,a⟩ h
    have ht := (P.admitted _ _ _).mp h
    rw [Tickets.channel_amp, ite_eq_left (show j.val < P.tickets.count (x,a) from ht),
      Checked.phase,hs,hp x j a ht]
    apply congrArg cis
    change 1/(2:ℝ)^s * _ = _ / (2:ℝ)^s
    ring
  · rintro z hz ⟨x,hx⟩
    rw [← hz.2, ← hx]
    exact hc x

end Prediction
end CoulombDynamics.Leaf
