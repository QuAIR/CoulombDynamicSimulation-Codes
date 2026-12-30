module

public import CoulombDynamics.Fermion.Translation

/-!
# Kinematic constraints on a transfer

A nonzero matrix element must involve momenta related by the actual
transfer vector. In particular spectators cannot contribute at first
order when the tested orbital and its companion have disjoint supports.
-/

@[expose] public section

noncomputable section

open Finset Matrix
open scoped ComplexConjugate Matrix.Norms.L2Operator
open CoulombDynamics.Model (Parameters Record Lattice idx singleShift)

namespace CoulombDynamics.Fermion

variable {m g : ℕ}

theorem transfer_nonzero {p : Parameters} {t : ℝ} {v : Lattice} {x z : Record m g → ℂ}
    (h : transferElement p t v x z ≠ 0) :
    ∃ a b, x a ≠ 0 ∧ z b ≠ 0 ∧ a.2 = b.2 ∧ idx a.1 = idx b.1 + v := by
  rw [transfer_expansion] at h
  obtain ⟨a, _, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨b, _, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ha
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro hz
    exact hb (by rw [hz, map_zero, zero_mul])
  · intro hz
    exact hb (by rw [hz, mul_zero, mul_zero])
  by_contra hz
  apply hb
  simp [hz]

theorem transfer_norm (p : Parameters) (t : ℝ) (v : Lattice) {x z : Record m g → ℂ}
    (hx : mass x = 1) (hz : mass z = 1) :
    ‖transferElement p t v x z‖ ≤ 1 := by
  let T := rotateOp p t (singleShift v : OrbOp m g)
  have hop : ‖T‖ ≤ 1 := rotateOp_norm _ _ _ (Model.singleShift_norm_le_one _)
  have hu : ampNorm (T *ᵥ z) ≤ 1 := by
    refine (Matrix.l2_opNorm_mulVec _ _).trans ?_
    change ‖T‖ * ampNorm z ≤ 1
    rw [ampNorm_of_mass hz, mul_one]
    exact hop
  have h := pair_cauchy x (T *ᵥ z)
  change _ ≤ mass x * mass (T *ᵥ z) at h
  rw [hx, one_mul, ← ampNorm_sq] at h
  exact (le_of_sq_le_sq h (ampNorm_nonneg _)).trans hu

theorem basis_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : basis i j ≠ 0) : j = i := by
  by_contra hn
  exact h (by simp [hn])

theorem transfer_disjoint {p : Parameters} {t : ℝ} {v : Lattice} {x z : Record m g → ℂ}
    (h : ∀ i, x i = 0 ∨ z i = 0) (hv : v = 0) : transferElement p t v x z = 0 := by
  by_contra hn
  obtain ⟨a, b, hx, hz, hs, he⟩ := transfer_nonzero hn
  rw [hv, add_zero] at he
  have hab := Prod.ext (Model.idx_injective m he) hs
  subst b
  exact (h a).elim hx hz

theorem spectator_collision (p : Parameters) (t : ℝ) (s : Record m g) {x z : Record m g → ℂ}
    (h : ∀ i, x i = 0 ∨ z i = 0) :
    collision p t x (basis s) z = 0 := by
  refine Finset.sum_eq_zero fun r _ => ?_
  have hd : transferElement p t (idx r) x z *
      transferElement p t (-idx r) (basis s) (basis s) = 0 := by
    by_cases hb : transferElement p t (-idx r) (basis s) (basis s) = 0
    · rw [hb, mul_zero]
    obtain ⟨a, b, ha, hb, _, he⟩ := transfer_nonzero hb
    rw [basis_ne ha, basis_ne hb] at he
    have hv : idx r = 0 := neg_eq_zero.mp (add_eq_left.mp he.symm)
    rw [transfer_disjoint h hv, zero_mul]
  have he : transferElement p t (idx r) (basis s) z *
      transferElement p t (-idx r) x (basis s) = 0 := by
    by_contra hh
    obtain ⟨ha, hb⟩ := mul_ne_zero_iff.mp hh
    obtain ⟨a, b, ha, hz, hs, hu⟩ := transfer_nonzero ha
    obtain ⟨c, d, hx, hd', ht, hw⟩ := transfer_nonzero hb
    rw [basis_ne ha] at hs hu
    rw [basis_ne hd'] at ht hw
    have hcb : c = b := by
      apply Prod.ext _ (ht.trans hs)
      apply Model.idx_injective m
      rw [hw, hu, add_neg_cancel_right]
    subst c
    exact (h b).elim hx hz
  rw [hd, he, sub_self, mul_zero]

end CoulombDynamics.Fermion
