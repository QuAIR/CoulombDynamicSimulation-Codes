module

public import CoulombDynamics.Leaf.Sampler

/-!
# Elementary physical path blocks

Both electron-pair directions and the signed nuclear amplitude use the
same shape of binary register. A noncanonical ordered edge is assigned
the zero block. The scaled identities below are for the exact rounded
physical table, including padded sources.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {n m g : ℕ} {σ : Type*} (p : Parameters) (S : Charges σ)
  {κ w : ℝ} (hκ : 4 ≤ κ * p.side^2)

theorem weight_amplitude (p : Parameters) (v : Lattice) :
    ‖(weight p v : ℂ)‖ ≤ weight p v := by
  rw [Complex.norm_real, Real.norm_of_nonneg (weight_nonneg _ _)]

include hκ in
theorem electron_cover {i j : Fin n} (hij : i ≠ j) (r : ℕ) :
    (electronKick i j).CoversWindow (r := r) p κ w (pairRelative (m := m) (g := g) i j) := by
  intro y v hv
  exact ⟨hv.2.1, hv.2.2.1, pair_window p hκ hij hv.2.2.2.1 hv.2.2.2.2⟩

include hκ in
theorem source_cover (i : Fin n) (r : ℕ) :
    (sourceKick i).CoversWindow (r := r) p κ w (sourceRelative (m := m) (g := g) i) := by
  intro y v hv
  exact ⟨hv.2.1, hv.2.2.1, source_window p hκ hv.2.2.2.1 hv.2.2.2.2⟩


def windowCollision (hm : 1 ≤ m) (hw : 1 ≤ w) (e : Edge n σ) :
    Scaled (Config n m g) (TransferCoins m) (4 * bareScale m * w)
      (low (energy κ) w (collision p S e)) := by
  rcases e with ⟨i|a,j|b⟩ <;> simp only [collision]
  · split
    next hij =>
      rw [pair_eq_edge]
      exact (electronKick i j).filtered p _ (weight_amplitude p) κ w hm hw
        (pairRelative i j) (electron_cover p hκ hij.ne)
    next => rw [low_zero]; exact Scaled.zero _ _ _
  · exact (sourceKick i).filtered p _ (sourceAmp_bound p (S.nonneg b) (S.le_one b) _)
      κ w hm hw (sourceRelative i) (source_cover p hκ i)
  · rw [low_zero]; exact Scaled.zero _ _ _
  · rw [low_zero]; exact Scaled.zero _ _ _

def bareCollision (hm : 1 ≤ m) (e : Edge n σ) :
    Scaled (Config n m g) (TransferCoins m) (512 * shellCount (2*m) * p.cutoff m)
      (collision p S e) := by
  rcases e with ⟨i|a,j|b⟩ <;> simp only [collision]
  · split
    · rw [pair_eq_edge]
      exact (electronKick i j).bare p _ (weight_amplitude p) hm
    · exact Scaled.zero _ _ _
  · exact (sourceKick i).bare p _ (sourceAmp_bound p (S.nonneg b) (S.le_one b) _) hm
  · exact Scaled.zero _ _ _
  · exact Scaled.zero _ _ _

end CoulombDynamics.Leaf
