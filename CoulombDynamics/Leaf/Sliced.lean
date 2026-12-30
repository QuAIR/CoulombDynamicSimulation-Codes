module

public import CoulombDynamics.Leaf.Affine
public import CoulombDynamics.Partition.LocalSlice

/-!
# Restricting addressed paths to active records

Embedding the active register with fixed spectators and rejecting a
change of spectator realizes the principal submatrix. Neither the mass
bound nor the address width increases under this operation.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Partition

namespace Channel

variable {ι κ γ α : Type*} (e : ι ≃ κ × γ) (z : γ)

def enter (x : κ × α) : ι × α := (e.symm (x.1,z),x.2)
def leave (x : ι × α) : κ × α := ((e x.1).1,x.2)

@[simp] theorem leave_enter (x : κ × α) : leave e (enter e z x) = x := by
  simp [enter,leave]

theorem enter_leave (x : ι × α) (hx : (e x.1).2 = z) : enter e z (leave e x) = x := by
  subst z
  simp [enter,leave]

variable [DecidableEq γ]

def slice (K : Channel ι α) : Channel κ α where
  forward x := leave e (K.forward (enter e z x))
  backward x := leave e (K.backward (enter e z x))
  amp x := if (e (K.forward (enter e z x)).1).2 = z then K.amp (enter e z x) else 0
  inverse x hx := by
    split at hx
    next h => rw [enter_leave _ _ _ h, K.inverse _ hx, leave_enter]
    · contradiction
  bound x := by
    split
    · exact K.bound _
    · simp

variable [DecidableEq ι] [DecidableEq κ] [Fintype α]

theorem raw_slice (K : Channel ι α) (x y : κ) :
    (K.slice e z).raw x y = K.raw (e.symm (x,z)) (e.symm (y,z)) := by
  rw [raw_apply, raw_apply]
  apply Finset.sum_congr rfl
  intro a _
  simp only [slice,leave,enter]
  have he (u : ι) : u = e.symm (x,z) ↔ (e u).1 = x ∧ (e u).2 = z := by
    rw [← Equiv.apply_eq_iff_eq e, Equiv.apply_symm_apply, Prod.ext_iff]
  simp only [he, ite_and]
  rfl

theorem matrix_slice (K : Channel ι α) :
    (K.slice e z).matrix = Subsystem.slice e z K.matrix := by
  ext x y
  rw [Subsystem.slice_apply, matrix, matrix, Matrix.smul_apply, Matrix.smul_apply, raw_slice]

end Channel

variable {ι κ γ α : Type*} [DecidableEq ι] [DecidableEq κ] [DecidableEq γ]
  [Fintype α] (e : ι ≃ κ × γ) (z : γ) {A L T : ℝ} {X : Matrix ι ι ℂ}

def Scaled.slice (B : Scaled ι α A X) :
    Scaled κ α A (Subsystem.slice e z X) :=
  ⟨B.path.slice e z, by rw [Channel.matrix_slice]; exact congrArg (Subsystem.slice e z) B.eval⟩

variable [Fintype ι] [Fintype κ] [Fintype γ] {F : ℝ → Matrix ι ι ℂ}

def Family.slice (P : Family ι α A L T F) :
    Family κ α A L T (fun t => Subsystem.slice e z (F t)) where
  rate_nonneg := P.rate_nonneg
  speed_nonneg := P.speed_nonneg
  continuous := Subsystem.slice_continuous e z P.continuous
  skew t := Subsystem.slice_skew e z (P.skew t)
  speed x hx y hy := (Subsystem.slice_norm e z (F x - F y)).trans (P.speed x hx y hy)
  select t ht := (P.select t ht).slice e z

end CoulombDynamics.Leaf
