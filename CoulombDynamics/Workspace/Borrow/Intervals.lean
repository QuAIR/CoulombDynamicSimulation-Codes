module

public import CoulombDynamics.Workspace.Borrow.PairSpace

/-!
# Exact packed intervals of the physical schedules

The offset is in the original normalized clock. The duration passed to
the partition solver is 32 times the duration of the physical interval.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow

open Matrix
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Model (Op Config Parameters)
open CoulombDynamics.Frame (Label GeneratorTable Dense recordCount ordered runTerms
  Charges chosenScale Covers energy rotationTerms centralTerms bareTerms)
open CoulombDynamics.Partition.ColorWord (path)

variable {n m g q J : ℕ} {σ B : Type*} [Fintype σ]
  {F : GeneratorTable n m g σ} {T a d : ℝ}

/-- Physical table properties required before packing. -/
structure Packable (q : ℕ) (T : ℝ) (F : GeneratorTable n m g σ) : Prop where
  dense : Dense (2 * recordCount n σ) q ((1/256)/16) T F
  exchange : Equivariant F

section Choices

variable [DecidableEq σ] (p : Parameters) (S : Charges σ) {κ : ℝ}

theorem ready_bare (hN : 1 ≤ recordCount n σ) (hm : 1 ≤ m) (hq : 1 ≤ q)
    (κ T : ℝ) : Packable q T (bareTerms p S κ : GeneratorTable n m g σ) :=
  ⟨Frame.bareTerms_dense p S κ hq hN hm (by norm_num) T, bare_equivariant p S κ⟩

theorem ready_rotation (hN : 1 ≤ recordCount n σ) (hJ : 1 ≤ J) (hq : 15 ≤ q)
    (hκ : 4 ≤ κ * p.side^2)
    (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale (recordCount n σ) m J q) J) :
    Packable q 1 (rotationTerms p S κ (chosenScale (recordCount n σ) m J q) q :
      GeneratorTable n m g σ) :=
  ⟨Frame.rotationTerms_dense p S hκ (Frame.chosenScale_ge hN hJ _ _) hc hJ hN
    (by norm_num) (by norm_num) (scale_for_packing _ _ _ _ hq), rotation_equivariant p S κ _ q⟩

theorem ready_central (hN : 1 ≤ recordCount n σ) (hJ : 1 ≤ J) (hq : 15 ≤ q)
    (hκ : 4 ≤ κ * p.side^2)
    (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale (recordCount n σ) m J q) J) (T : ℝ) :
    Packable q T (centralTerms p S κ (chosenScale (recordCount n σ) m J q) q :
      GeneratorTable n m g σ) :=
  ⟨Frame.centralTerms_dense p S hκ (Frame.chosenScale_ge hN hJ _ _) hc hJ hN
    (by norm_num) (by norm_num) (scale_for_packing _ _ _ _ hq) T, central_equivariant p S κ _ q⟩

end Choices

def offset (F : GeneratorTable n m g σ) (a : ℝ) : GeneratorTable n m g σ :=
  fun e t => F e (a+t)

theorem Packable.shift (h : Packable q T F) (ha : 0 ≤ a) (hd : a+d ≤ T) :
    Packable q d (offset F a) where
  dense := {
    supported := fun e t => h.dense.supported e (a+t)
    skew := fun e t => h.dense.skew e (a+t)
    continuous := fun e => (h.dense.continuous e).comp (continuous_const.add continuous_id)
    size := fun e t => h.dense.size e (a+t)
    bound := fun e he t ht => h.dense.bound e he (a+t)
      ⟨add_nonneg ha ht.1,(add_le_add_right ht.2 _).trans hd⟩ }
  exchange := fun π e t => h.exchange π e (a+t)

theorem Packable.run_unitary (h : Packable q T F) (t : ℝ) :
    runTerms F t ∈ unitaryGroup (Config n m g) ℂ := by
  apply Frame.ordered_unitary
  · exact continuous_finsetSum _ fun e _ => h.dense.continuous e
  intro s
  simp [Matrix.conjTranspose_sum, h.dense.skew, Finset.sum_neg_distrib]

theorem Packable.run_offset (h : Packable q T F) (a d : ℝ) :
    runTerms (offset F a) d = runTerms F (a+d) * (runTerms F a)ᴴ := by
  let G : ℝ → Op n m g := fun t => ∑ e, F e t
  have hc : Continuous G := continuous_finsetSum _ fun e _ => h.dense.continuous e
  have hs (t : ℝ) : (G t)ᴴ = -G t := by
    simp [G, Matrix.conjTranspose_sum, h.dense.skew, Finset.sum_neg_distrib]
  suffices ordered (fun t => G (a+t)) = fun t =>
      ordered G (a+t) * (ordered G a)ᴴ from congrFun this d
  refine Frame.ordered_unique (hc.comp (continuous_const.add continuous_id))
    (fun t => hs (a+t)) ?_ ?_
  · intro t
    have h₁ := (Frame.ordered_deriv hc (a+t)).scomp t ((hasDerivAt_id' t).const_add a)
    simp only [one_smul] at h₁
    apply (h₁.mul_const (ordered G a)ᴴ).congr_deriv
    exact mul_assoc _ _ _
  rw [add_zero]
  exact (h.run_unitary a).2

theorem Packing.interval [Fintype B] [DecidableEq B] (P : Packing (Label n σ) B)
    (h : Packable q T F) (ha : 0 ≤ a) (hd : a+d ≤ T) :
    path (P.table (offset F a)) (32*d) = runTerms F (a+d) * (runTerms F a)ᴴ :=
  (P.path_endpoint (h.shift ha hd).dense).trans (h.run_offset _ _)

end CoulombDynamics.Workspace.Borrow
