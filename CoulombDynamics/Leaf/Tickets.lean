module

public import CoulombDynamics.Leaf.ChannelError

/-!
# One shared acceptance ticket

All factors on an addressed path are multiplied before thresholding.
The same ticket is kept on the output, so its coherent average realizes
the desired dyadic magnitude in both orientations.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Workspace

structure Tickets {ι α : Type*} (K : Channel ι α) (r : ℕ) where
  count : ι × α → ℕ
  angle : ι × α → ℝ
  fits : ∀ x, count x ≤ r
  legal : ∀ x, 0 < count x → K.backward (K.forward x) = x

namespace Tickets

variable {ι α : Type*} {K : Channel ι α} {r : ℕ} (P : Tickets K r)

def value (x : ι × α) : ℂ := ((P.count x : ℝ) / r) • cis (P.angle x)

theorem value_bound (x : ι × α) : ‖P.value x‖ ≤ 1 := by
  rw [value, norm_smul, norm_cis, mul_one, Real.norm_of_nonneg (by positivity)]
  by_cases h : r = 0
  · simp [h]
  · exact (div_le_one (by positivity)).mpr (by exact_mod_cast P.fits x)

def estimate : Channel ι α :=
  K.replace P.value (fun x hx => P.legal x (Nat.pos_of_ne_zero (fun h =>
    hx (by simp [value, h])))) P.value_bound

def draw (i : Fin r) : Channel ι α :=
  K.replace (fun x => Grid.ticket r (P.count x) (cis (P.angle x)) i)
    (by
      intro x hx
      unfold Grid.ticket at hx
      split at hx
      next h => exact P.legal _ (Nat.zero_le _ |>.trans_lt h)
      · contradiction)
    (by intro x; unfold Grid.ticket; split <;> simp)

def channel : Channel ι (Fin r × α) := Channel.select P.draw

@[simp] theorem channel_amp (x : ι) (i : Fin r) (a : α) :
    P.channel.amp (x,i,a) = if i.val < P.count (x,a) then cis (P.angle (x,a)) else 0 := rfl

@[simp] theorem channel_forward (x : ι) (i : Fin r) (a : α) :
    P.channel.forward (x,i,a) = ((K.forward (x,a)).1, i, (K.forward (x,a)).2) := rfl

variable [DecidableEq ι] [Fintype α]

theorem raw_mean : average (fun i => (P.draw i).raw) = P.estimate.raw := by
  ext x y
  rw [average_apply, average, Channel.raw_apply]
  simp_rw [Channel.raw_apply]
  rw [Finset.sum_comm, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  by_cases h : (K.forward (y,a)).1 = x
  · simp only [draw, estimate, Channel.replace, h, ite_true]
    exact Grid.ticket_sum (P.fits _) _
  · simp [draw, estimate, Channel.replace, h]

theorem matrix_eq : P.channel.matrix = P.estimate.matrix := by
  rw [channel, Channel.matrix_select]
  simp only [Channel.matrix, average_smul, P.raw_mean]

variable [Fintype ι]

theorem error {ε : ℝ} (he : 0 < ε) (h : ∀ x, ‖P.value x - K.amp x‖ ≤ ε) :
    ‖P.channel.matrix - K.matrix‖ ≤ ε := by
  rw [P.matrix_eq]
  exact K.error P.estimate rfl rfl he h

end Tickets
end CoulombDynamics.Leaf
