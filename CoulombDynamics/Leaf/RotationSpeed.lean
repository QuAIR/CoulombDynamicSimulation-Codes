module

public import CoulombDynamics.Leaf.PhaseSpeed

/-!
# Speed of the coupling rotation

Extract one homogeneous coefficient at a time. Applying the same
support selector without the degree register bounds every coefficient,
so the derivative of the rotation polynomial costs at most q squared.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

namespace Catalog

variable {V σ : Type*} {n m g q J W f w : ℕ} {κ : ℝ}
  [Fintype σ] [DecidableEq σ] [DecidableEq V]
  (C : Catalog (Label n σ) V) (e : Fin W ↪ V) (p : Parameters) (S : Charges σ)
  (hm : 1 ≤ m) (hN : 1 ≤ recordCount n σ) (hW : f * W ≤ 8 * recordCount n σ)
  (hw : W ≤ w) (hκ : 4 ≤ κ * p.side^2) (hq : 32 ≤ q) (hJ : 1 ≤ J)
  (hc : Covers (energy κ : Config n m g → ℝ) (chosenScale (recordCount n σ) m J q) J)

def coefficientBlock (j : ℕ) (hj : j < q) :
    Scaled (Config n m g) (GroupPaths w q (Tapes m J q q)) (groupCost w q 1)
      (C.generator e f (inverseComponent p S κ (chosenScale (recordCount n σ) m J q) j) 0) := by
  classical
  have hD := chosenScale_ge hN hJ m q
  let D := chosenScale (recordCount n σ) m J q
  have h := inverseTable_law p S hκ hD hc j
  let B (s : Finset V) : Op n m g := contributions C.pack s (inverseTable p S κ D j)
  have hs : ∀ s, B s ≠ 0 → 1 ≤ s.card ∧ s.card ≤ q+1 := by
    intro s hn
    obtain ⟨r,hr,hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hn
    have hb := h.support_size hz
    rw [← (Finset.mem_filter.mp hr).2]
    have hne : r.Nonempty := Finset.card_pos.mp (by omega)
    exact ⟨Finset.card_pos.mpr (hne.image _), Finset.card_image_le.trans (by omega)⟩
  apply groupBlock (B := B) e _ hN zero_lt_one hW hw hs
  intro s hs
  let K := degreeBlock (c := 1) zero_lt_one (C.lookup e s hs) h
    (fun u => (rotationPath p S hm hκ hD hJ hc q j u).cast (one_mul _).symm rfl)
    hN hq hJ (by omega)
  exact K.cast (by rw [Finset.card_map]) rfl

include hm hN hW hw hκ hq hJ hc in
theorem rotation_speed :
    Grid.Speed (C.generator (m := m) (g := g) e f
      (rotationTerms p S κ (chosenScale (recordCount n σ) m J q) q)) 1
      ((q:ℝ)^2 * groupCost w q 1) := by
  apply polynomial_speed (C.generator_rotation e f p S κ _ q)
  intro j hj
  exact ((C.coefficientBlock e p S hm hN hW hw hκ hq hJ hc j hj).entries
    (groupCost_pos zero_lt_one _ _).le).opNorm

end Catalog
end CoulombDynamics.Leaf
