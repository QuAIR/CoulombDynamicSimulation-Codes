module

public import CoulombDynamics.Leaf.Temporal

/-!
# Summing the inherited local generators

The restriction to active records preserves continuity, skew symmetry,
and common interaction-picture phases. These properties hold after
any nonnegative real rescaling of the clock as well.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

namespace Catalog

variable {V σ : Type*} [Fintype σ] [DecidableEq V]
  {W n m g q slots : ℕ} {d T ξ : ℝ} {F : GeneratorTable n m g σ}
  (C : Catalog (Label n σ) V) (e : Fin W ↪ V) (f : ℕ)

theorem continuous (h : Dense slots q ξ T F) : Continuous (C.generator e f F) := by
  unfold generator activeSum cluster
  dsimp only
  apply continuous_finsetSum
  intro s _
  exact (continuous_finsetSum
    (Finset.univ.filter fun r : Finset (Label n σ) => r.image C.pack = s.map e)
    (fun r _ => h.continuous r)).const_smul ((f:ℝ)^(s.card-1))

theorem skew (h : Dense slots q ξ T F) (t : ℝ) :
    (C.generator e f F t)ᴴ = - C.generator e f F t := by
  simp only [generator, activeSum, cluster, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    star_trivial, h.skew, Finset.sum_neg_distrib, smul_neg]

theorem pictured (E : Config n m g → ℝ) (h : ∀ r, Pictured E d (F r)) :
    Pictured E d (C.generator e f F) := by
  unfold generator activeSum cluster
  dsimp only
  apply Pictured.sum (B := fun (s : Finset (Fin W)) t => (f:ℝ)^(s.card-1) •
    ∑ r ∈ Finset.univ.filter (fun r : Finset (Label n σ) => r.image C.pack = s.map e), F r t)
  intro s
  exact (Pictured.sum _ h).smul _

theorem generator_sum {α : Type*} (s : Finset α)
    (G : α → GeneratorTable n m g σ) (t : ℝ) :
    C.generator e f (fun r u => ∑ a ∈ s, G a r u) t = ∑ a ∈ s, C.generator e f (G a) t := by
  simp only [generator, activeSum, cluster]
  rw [Finset.sum_comm (s := s)]
  apply Finset.sum_congr rfl
  intro r _
  rw [Finset.sum_comm, Finset.smul_sum]

theorem generator_smul (F : GeneratorTable n m g σ) (z : ℝ → ℂ) (t : ℝ) :
    C.generator e f (fun r u => z u • F r u) t = z t • C.generator e f F t := by
  simp only [generator, activeSum, cluster]
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [← Finset.smul_sum, smul_comm]

variable [DecidableEq σ] (p : Parameters) (S : Charges σ) (κ D : ℝ)

def inverseComponent (j : ℕ) : GeneratorTable n m g σ :=
  fun s _ => onSupport (inverseTable p S κ D j) s

theorem generator_rotation (q : ℕ) (t : ℝ) :
    (C.generator e f (rotationTerms p S κ D q) t : Op n m g) =
      ∑ j ∈ Finset.range q, (-(t:ℂ)^j) • C.generator e f (inverseComponent p S κ D j) 0 := by
  let G (j : ℕ) (r : Finset (Label n σ)) (u : ℝ) : Op n m g :=
    (-(u:ℂ)^j) • inverseComponent p S κ D j r u
  apply (C.generator_sum e f (Finset.range q) G t).trans
  exact Finset.sum_congr rfl fun j _ => C.generator_smul e f (inverseComponent p S κ D j)
    (fun u => -(u:ℂ)^j) t

end Catalog
end CoulombDynamics.Leaf
