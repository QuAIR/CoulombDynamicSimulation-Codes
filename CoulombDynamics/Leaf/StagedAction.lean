module

public import CoulombDynamics.Execution.Address
public import CoulombDynamics.Leaf.Staging

/-!
# Transferring legality through loading and unloading

Both directions of the signal block act invariantly on the represented
input. Injectivity of the loader excludes a collision with an illegal
codeword even though the powered circuit tests only the cache.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace
open Function.Embedding Network
set_option synthInstance.maxSize 2048

namespace Staging

variable {I U D W A : Type} [Fintype I] [Address I] [DecidableEq I] [Fintype U] [DecidableEq U]
  [Fintype D] [Address D] [DecidableEq D] [Fintype W] [Address W] [DecidableEq W] [Fintype A] [Address A] [DecidableEq A]
  {b s q : ℕ} (p : RawScheme I b) (c : Staging (D ⊕ W) A) (e : I ↪ (D ⊕ W) ⊕ A) (r : I → Bool)

variable {ι α : Type*} [DecidableEq ι] [DecidableEq α]
  {u : ι ↪ Bits D} {f : Bits W ≃ α} {K : Channel ι α}

theorem checked_entry (s : ℕ) (x y : Bits (D ⊕ W)) :
    Code.eval (c.run e (p.protect.check s r).circuit) (Sum.elim y 0) (Sum.elim x 0) =
      Code.eval ((p.expanded e).protect.check s (RawScheme.mask e r)).circuit
        (Sum.elim (c.inject y) 0) (Sum.elim (c.inject x) 0) := by
  rw [entry]
  exact p.expanded_projection e r s (c.inject x) (c.inject y)

omit [DecidableEq ι] [DecidableEq α] [Address A] [Address D] [Address W] in
theorem range_inject (u : ι ↪ Bits D) (f : Bits W ≃ α) (x : Bits D) (j : Bits W) :
    c.inject (Sum.elim x j) ∈ Set.range ((packBits u f).trans c.inject) ↔ x ∈ Set.range u := by
  rw [← range_packBits u f x j]
  simp [Set.mem_range,c.inject.injective.eq_iff]

theorem checked_action
    (hc : ((p.expanded e).protect.check s (RawScheme.mask e r)).Compiles
      ((packBits u f).trans c.inject) K) :
    Action u f K (c.run e (p.protect.check s r).circuit) := by
  constructor
  · intro x y i j
    rw [localEntry,checked_entry]
    simpa only [Function.Embedding.trans_apply,packBits_read] using hc.equality (y,f j) (x,f i)
  · intro x y i j hn
    rw [localEntry,checked_entry] at hn
    simpa only [range_inject] using hc.separate _ _ hn

end Staging
end CoulombDynamics.Leaf
