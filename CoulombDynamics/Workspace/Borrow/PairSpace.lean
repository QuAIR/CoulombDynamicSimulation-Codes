module

public import CoulombDynamics.Workspace.Borrow.Preserve

/-!
# Reuse of donor pairs across ideal calls

The promise holds on the entire negative exchange eigenspace for the
chosen pairs. Products of ideal propagators and reversed products have
the same property, with no hypothesis about states outside that space.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Matrix
open CoulombDynamics.Model (Op Config permOp)
open CoulombDynamics.Frame (Label GeneratorTable Dense recordCount)
open CoulombDynamics.Partition (Edge)
open CoulombDynamics.Partition.ColorWord (colorPath)

variable {n m g q b : ℕ} {σ B : Type*} {I : Type} {p : I × Bool ↪ Fin n}
  {U V : Op n m g}

def Respects (p : I × Bool ↪ Fin n) (U : Op n m g) : Prop :=
  ∀ i, permOp (Equiv.swap (p (i,false)) (p (i,true))) U = U

theorem Respects.mul (hU : Respects p U) (hV : Respects p V) : Respects p (U * V) := by
  intro i
  rw [map_mul, hU i, hV i]

theorem Respects.adjoint (hU : Respects p U) : Respects p Uᴴ := by
  intro i
  rw [permOp_adjoint, hU i]

theorem Respects.one (p : I × Bool ↪ Fin n) : Respects p (1 : Op n m g) :=
  fun _ => map_one _

theorem Respects.apply (hU : Respects p U) {ψ : Config n m g → ℂ} (hψ : Paired p ψ) :
    Paired p (U *ᵥ ψ) := by
  intro i x
  simpa using Model.mulVec_exchange U _ (hU i) ψ (-1) (fun x => by simp [hψ i]) x

namespace Packing

variable {P : Packing (Label n σ) B}

def Together (P : Packing (Label n σ) B) (p : I × Bool ↪ Fin n) : Prop :=
  ∀ i, P.label (.inl (p (i,false))) = P.label (.inl (p (i,true)))

theorem consecutive_together {base k : ℕ} (h : base + 2*k ≤ n) (hb : base % 2 = 0) :
    (consecutive n σ).Together (pairs base h) := consecutive_pair h hb

variable [Fintype σ] [Fintype B] [DecidableEq B] {F : GeneratorTable n m g σ} {ξ T : ℝ}

theorem Together.weighted (hp : P.Together p) (hf : Equivariant F)
    (h : Dense (2 * recordCount n σ) q ξ T F) (w : Edge B → ℝ) (t : ℝ) :
    Respects p (P.weighted F w t) :=
  fun i => P.permOp_weighted (P.preserves_swap (hp i)) hf h w t

theorem Together.color (hp : P.Together p) (hf : Equivariant F)
    (h : Dense (2 * recordCount n σ) q ξ T F) (c : B → ZMod b) (t : ℝ) :
    Respects p (colorPath (P.table F) c t) :=
  hp.weighted hf h (fun e => e.scaled c) t

end Packing

end CoulombDynamics.Workspace.Borrow
