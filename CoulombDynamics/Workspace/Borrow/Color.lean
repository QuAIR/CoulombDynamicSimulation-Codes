module

public import CoulombDynamics.Workspace.Borrow.Grouped
public import CoulombDynamics.Frame.Propagation

/-!
# The generator and physical endpoint after pairing

The rescaling is exact in both directions. A two-body interaction whose
endpoints belong to the same label has coefficient one under every
coloring, even when its packed support contains only one element.
-/

@[expose] public section
noncomputable section

namespace CoulombDynamics.Workspace.Borrow.Packing

open Matrix Finset
open scoped Matrix.Norms.L2Operator
open CoulombDynamics.Model (Op)
open CoulombDynamics.Frame (Label GeneratorTable Dense recordCount runTerms ordered)
open CoulombDynamics.Partition (Edge)
open CoulombDynamics.Partition.ColorWord (full path)

variable {n m g q b : ℕ} {σ B : Type*} [Fintype σ] [DecidableEq B]
  (P : Packing (Label n σ) B) {F : GeneratorTable n m g σ} {ξ T : ℝ}

omit [Fintype σ] [DecidableEq B] in
theorem two_members {x y : Label n σ} (hx : P.label x = P.label y)
    (hxy : x ≠ y) (z : Label n σ) (hz : P.label z = P.label x) : z = x ∨ z = y := by
  have hn : P.side x ≠ P.side y := fun he => hxy (P.unique _ _ hx he)
  by_cases he : P.side z = P.side x
  · exact Or.inl (P.unique _ _ hz he)
  have hbo : ∀ a b c : Bool, a ≠ b → c ≠ a → c = b := by decide
  exact Or.inr (P.unique _ _ (hz.trans hx) (hbo _ _ _ hn he))

theorem same_pair [DecidableEq σ] (h : Dense (2 * recordCount n σ) q ξ T F)
    {x y : Label n σ} (hx : P.label x = P.label y) (hxy : x ≠ y) (t : ℝ) :
    P.grouped F {P.label x} t = (1/32:ℝ) • F {x,y} (t/32) := by
  have hm : ({x,y} : Finset (Label n σ)) ∈ P.fiber {P.label x} := by
    simp [hx]
  unfold grouped
  congr 1
  refine Finset.sum_eq_single_of_mem _ hm ?_
  intro e he hne
  by_contra hn
  have hs : e ⊆ {x,y} := by
    intro z hz
    have h₁ := mem_image_of_mem P.label hz
    rw [P.mem_fiber.mp he, mem_singleton] at h₁
    simpa using P.two_members hx hxy z h₁
  exact hne (eq_of_subset_of_card_le hs (by
    simpa [hxy] using (h.size _ _ hn).1))

theorem same_pair_colored [DecidableEq σ] (h : Dense (2 * recordCount n σ) q ξ T F)
    {x y : Label n σ} (hx : P.label x = P.label y) (hxy : x ≠ y)
    (c : B → ZMod b) (t : ℝ) :
    let s : Edge B := ⟨{P.label x}, singleton_nonempty _⟩
    s.scaled c • P.table F s t = (1/32:ℝ) • F {x,y} (t/32) := by
  intro s
  have h₁ : s.scaled c = 1 := sub_eq_zero.mp (s.singleton_centered c (card_singleton _))
  rw [h₁, one_smul]
  exact P.same_pair h hx hxy t

variable [Fintype B]

theorem path_eq (h : Dense (2 * recordCount n σ) q ξ T F) (t : ℝ) :
    path (P.table F) t = runTerms F (t/32) := by
  let G : ℝ → Op n m g := fun t => ∑ s, F s t
  have hc : Continuous G := continuous_finsetSum _ fun e _ => h.continuous e
  have hs := P.table_smooth h
  suffices ordered (full (P.table F)) = fun t => ordered G (t/32) from congrFun this t
  refine Frame.ordered_unique hs.full_continuous hs.full_skew ?_ (by simp)
  intro s
  rw [P.table_full h, Matrix.smul_mul]
  exact (Frame.ordered_deriv hc (s/32)).scomp s ((hasDerivAt_id' s).div_const 32)

theorem path_endpoint (h : Dense (2 * recordCount n σ) q ξ T F) :
    path (P.table F) (32*T) = runTerms F T := by
  rw [P.path_eq h, show 32*T/32=T by ring]

end CoulombDynamics.Workspace.Borrow.Packing
