module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Workspace.Cache.Stream

/-!
# Accessing every row without constructing an array of instructions
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Cache

open Execution

open CoulombDynamics.Uniform

variable {I D : Type} [Fintype I] [Address I] [Fintype D] [Address D] {w : ℕ}

/-- A quantum row is exchanged with the slot. -/
def gatherWalk (e : I ↪ Word w) (D : Type) [Fintype D] [Address D] (L : ℕ) :
    Uniform.Walk (Fintype.card I) (10*w+2+5*(3*Fintype.card D)+L+1) 2 (gather e D L) where
  code := gatherStream e D L
  emit := emit_gather _ _ _
  bound := (bound_gather _ _ _).mono (by omega) le_rfl (by
    rw [Nat.mul_add (Fintype.card I+1) _ 1, Nat.mul_one, Nat.mul_add (Fintype.card I+1) _ L, Nat.mul_comm L]
    omega)

/-- The same port is reused for every classical constant. -/
def classicalWalk (e : I ↪ Word w) (f : I → Bits D) (L : ℕ) :
    Uniform.Walk (Fintype.card I) (10*w+2+5*Fintype.card D+L+1) 2 (classical e f L) where
  code := classicalStream e f L
  emit := emit_classical _ _ _
  bound := (bound_classical _ _ _).mono (by omega) le_rfl (by
    rw [Nat.mul_add (Fintype.card I+1) _ 1, Nat.mul_one, Nat.mul_add (Fintype.card I+1) _ L, Nat.mul_comm L]
    omega)

end CoulombDynamics.Workspace.Cache
