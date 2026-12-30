module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Partition.ControlWord
public import CoulombDynamics.Partition.PhysicalSigns

/-!
# The local operations leave every data basis word unchanged

These identities isolate the one-register matrices that will be run at
the heads of the large windows. They include the two distinct reflections
and the sign of the whole interpolation node, including both dummy labels.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.ControlWord

open Execution Matrix SignalPlan
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 2048

variable {S α : Type} {K : ℕ} (L : SignalPlan K) [Fintype S] [Address S] [DecidableEq S]

def pair (x : α) (a : Name S K) : SignalPlan.Joint α S K :=
  (((x,a.1.1),a.1.2),a.2)

omit [Fintype S] [DecidableEq S] [Address S] in
theorem pair_eq (x y : α) (a b : Name S K) : pair x a = pair y b ↔ x = y ∧ a = b := by
  simp [pair,Prod.ext_iff,and_assoc]

def amp (upper : Bool) (a : Name S K) := L.amplitudeAt S upper a.1.2 a.2

def basis (S : Type) [Fintype S] [Address S] [DecidableEq S] (upper : Bool) :
    Matrix (Name S K) Unit ℂ := Matrix.of fun a _ => amp L upper a

def turn (S : Type) [Fintype S] [Address S] [DecidableEq S] (upper minus : Bool) :=
  Register.signed minus (basis L S upper)

def sign (a : Name S K) : ℂ :=
  if a.2 = 0 then (-1 : ℂ) ^ (Wall.order K a.1.2).val else 1

omit [DecidableEq S] [Address S] in
theorem sign_entry (a b : Name S K) :
    Partition.controlled (Register.signs (Unit × Bits S) K) (pair () a) (pair () b) =
      if a = b then sign a else 0 := by
  rcases a with ⟨⟨s,j⟩,t⟩
  rcases b with ⟨⟨u,i⟩,r⟩
  simp only [pair,Partition.controlled,Register.signs,blockDiagonal_apply,sign,
    Prod.mk.injEq]
  split_ifs <;> simp_all [blockDiagonal_apply,Matrix.one_apply]
  tauto

variable [DecidableEq α]

theorem input_entry (upper : Bool) (x y : α) (a : Name S K) :
    L.input α S upper (pair x a) y =
      amp L upper a * (1 : Matrix α α ℂ) x y := by
  rw [pair,L.input_entry,Matrix.one_apply]
  rfl

theorem unit_entry (upper : Bool) (a : Name S K) :
    L.input Unit S upper (pair () a) () = basis L S upper a () := by
  rw [input_entry,Matrix.one_apply_eq,mul_one]
  rfl

variable [Fintype α]

theorem output_entry (upper : Bool) (U : Matrix α α ℂ) (x y : α) (a : Name S K) :
    (L.input α S upper * U) (pair x a) y = amp L upper a * U x y := by
  rw [Matrix.mul_apply]
  simp [input_entry,Matrix.one_apply]

theorem ref_entry (upper : Bool) (x y : α) (a b : Name S K) :
    reflection (L.input α S upper) (pair x a) (pair y b) =
      reflection (basis L S upper) a b * (1 : Matrix α α ℂ) x y := by
  simp only [reflection,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,Matrix.mul_apply,
    Matrix.conjTranspose_apply,input_entry,Matrix.one_apply,pair_eq,basis,Matrix.of_apply]
  simp [mul_ite,ite_mul]
  by_cases h : x = y <;> simp [h]

theorem turn_entry (upper minus : Bool) (x y : α) (a b : Name S K) :
    Register.signed minus (L.input α S upper) (pair x a) (pair y b) =
      turn L S upper minus a b * (1 : Matrix α α ℂ) x y := by
  cases minus <;> simp [turn,Register.signed,ref_entry]

end CoulombDynamics.Partition.ControlWord
