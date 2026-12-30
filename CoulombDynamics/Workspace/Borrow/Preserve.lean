module

public import CoulombDynamics.Workspace.Borrow.Color

/-!
# Exchange invariance of each complete color evolution

Permuting the two members of a packed label permutes the lifts of every
support among themselves. The argument applies to arbitrary constant
real weights on packed supports, hence to each coloring and each
individual color.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Model (Op Config permOp)
open CoulombDynamics.Frame (Label GeneratorTable Dense recordCount ordered)
open CoulombDynamics.Partition (Edge)
open CoulombDynamics.Partition.ColorWord (colorPath)

variable {n m g q b : ℕ} {σ B : Type*} {π : Equiv.Perm (Fin n)}

theorem permOp_adjoint (π : Equiv.Perm (Fin n)) (M : Op n m g) :
    permOp π Mᴴ = (permOp π M)ᴴ := by ext; rfl

theorem permOp_ordered {G : ℝ → Op n m g} (hc : Continuous G)
    (hs : ∀ t, (G t)ᴴ = -G t) (h : ∀ t, permOp π (G t) = G t) (t : ℝ) :
    permOp π (ordered G t) = ordered G t := by
  let L : Op n m g →L[ℝ] Op n m g :=
    ((permOp π).toLinearEquiv.toLinearMap.restrictScalars ℝ).toContinuousLinearMap
  suffices ordered G = L ∘ ordered G from (congrFun this t).symm
  refine Frame.ordered_unique hc hs ?_ ?_
  · intro s
    apply (L.hasFDerivAt.comp_hasDerivAt s (Frame.ordered_deriv hc s)).congr_deriv
    change permOp π (G s * ordered G s) = G s * permOp π (ordered G s)
    rw [map_mul, h]
  simp
  exact map_one (permOp π)

namespace Packing

variable (P : Packing (Label n σ) B) {F : GeneratorTable n m g σ} {ξ T : ℝ}

def Preserves (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ x, P.label (renameLabel π x) = P.label x

theorem preserves_swap {i j : Fin n} (h : P.label (.inl i) = P.label (.inl j)) :
    P.Preserves (Equiv.swap i j) := by
  rintro (k|a)
  · change P.label (.inl (Equiv.swap i j k)) = _
    by_cases hi : k = i
    · rw [hi, Equiv.swap_apply_left, h]
    by_cases hj : k = j
    · rw [hj, Equiv.swap_apply_right, h]
    rw [Equiv.swap_apply_of_ne_of_ne hi hj]
  rfl

variable [Fintype σ] [DecidableEq B]

omit [Fintype σ] in
theorem preserves_image (hπ : P.Preserves π) (e : Finset (Label n σ)) :
    (e.map (renameLabel π).toEmbedding).image P.label = e.image P.label := by
  ext b
  simp only [mem_image, mem_map, Equiv.coe_toEmbedding]
  constructor
  · rintro ⟨x,⟨y,hy,rfl⟩,he⟩
    exact ⟨y,hy,(hπ y).symm.trans he⟩
  rintro ⟨x,hx,he⟩
  exact ⟨_,⟨x,hx,rfl⟩,(hπ x).trans he⟩

theorem permOp_table (hπ : P.Preserves π) (hf : Equivariant F) (e : Edge B) (t : ℝ) :
    permOp π (P.table F e t) = P.table F e t := by
  unfold table Partition.ColorWord.nonemptyTable grouped
  rw [permOp_real, map_sum]
  congr 1
  apply Finset.sum_equiv (renameLabel π).finsetCongr
  · intro s
    rw [mem_fiber, mem_fiber, Equiv.finsetCongr_apply, P.preserves_image hπ]
  exact fun s _ => hf π s _

variable [Fintype B]

def weighted (F : GeneratorTable n m g σ) (w : Edge B → ℝ) (t : ℝ) : Op n m g :=
  ordered (fun t => ∑ e, w e • P.table F e t) t

theorem permOp_weighted (hπ : P.Preserves π) (hf : Equivariant F)
    (h : Dense (2 * recordCount n σ) q ξ T F) (w : Edge B → ℝ) (t : ℝ) :
    permOp π (P.weighted F w t) = P.weighted F w t := by
  have hs := P.table_smooth h
  apply permOp_ordered
  · exact continuous_finsetSum _ fun e _ => (hs.continuous e).const_smul (w e)
  · intro u
    simp [Matrix.conjTranspose_sum, hs.skew, Finset.sum_neg_distrib]
  intro u
  simp only [map_sum, permOp_real, P.permOp_table hπ hf]

theorem permOp_colorPath (hπ : P.Preserves π) (hf : Equivariant F)
    (h : Dense (2 * recordCount n σ) q ξ T F) (c : B → ZMod b) (t : ℝ) :
    permOp π (colorPath (P.table F) c t) = colorPath (P.table F) c t :=
  P.permOp_weighted hπ hf h (fun e => e.scaled c) t

end Packing

end CoulombDynamics.Workspace.Borrow
