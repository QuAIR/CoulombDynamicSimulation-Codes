module

public import CoulombDynamics.Endpoints.RootTable
public import CoulombDynamics.Execution.Recode

/-!
# Reindexing the table and restoring the physical propagator
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.FinalTime.Full

open Model Execution CoulombDynamics.Frame

open CoulombDynamics.Partition CoulombDynamics.Partition.ColorWord Matrix
open scoped Matrix.Norms.L2Operator

open scoped Classical

variable {n m g q N Q w : ℕ} {σ V : Type} {ξ t u δ : ℝ}
    {F : GeneratorTable n m g σ}

theorem root_full [Fintype σ] (h : Dense (2*N) q ξ t F) (j : Fin N ≃ Label n σ) (u : ℝ) :
    full (roster j.toEmbedding 1 (shiftTable F u)) = Leaf.affine (generator F) u 1 := by
  have hz (v : ℝ) : F ∅ (u+v) = 0 := by
    by_contra hf
    simpa using (h.size _ _ hf).1
  have he : j.symm.toEmbedding.trans j.toEmbedding = Function.Embedding.refl _ := by
    ext x
    simp
  funext v
  rw [shiftTable,full_roster_equiv (B:=fun s t => F s (u+t)) hz _ j.symm]
  simp only [Nat.cast_one,one_pow,one_smul,he,Finset.map_refl,Leaf.affine,one_mul,generator]

theorem root_path [Fintype σ] (h : Dense (2*N) q ξ t F) (j : Fin N ≃ Label n σ)
    (hf : Flow (generator F)) (u δ : ℝ) :
    path (roster j.toEmbedding 1 (shiftTable F u)) δ =
      Frame.ordered (Leaf.affine (generator F) u δ) 1 := by
  rw [path,root_full h,Leaf.affine_ordered hf.continuous hf.skew,
    Leaf.affine_ordered hf.continuous hf.skew]
  simp only [one_mul,mul_one]

variable (D : Window.System n m g N w σ V) (j : Fin N ≃ V)

theorem active_all (i : Fin n) : D.active (root j) i :=
  j.surjective (D.pack (.inl i))

def restrictAll : Config n m g ≃ D.Data (root j) where
  toFun x i := x i.val
  invFun y i := y ⟨i,active_all D j i⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem target_apply (δ : ℝ) (x y : Config n m g) :
    D.target (root j) δ (restrictAll D j x) (restrictAll D j y) =
      path (roster j.toEmbedding 1 D.G) δ x y := by
  have hh := congrFun (congrFun (D.inflate_target (root j) δ) x) y
  rw [Subsystem.inflate_apply,ite_eq_left] at hh
  · exact hh
  funext i
  exact False.elim (i.property (active_all D j i.val))

theorem target_intertwines (δ : ℝ) :
    D.target (root j) δ * encode (restrictAll D j).toEmbedding =
      encode (restrictAll D j).toEmbedding * path (roster j.toEmbedding 1 D.G) δ := by
  ext a y
  obtain ⟨x,rfl⟩ := (restrictAll D j).surjective a
  simpa [Matrix.mul_apply] using target_apply D j δ x y

end CoulombDynamics.FinalTime.Full
