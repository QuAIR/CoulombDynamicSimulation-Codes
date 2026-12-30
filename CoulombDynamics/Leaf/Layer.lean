module

public import CoulombDynamics.Leaf.Kick
public import CoulombDynamics.Leaf.Scaled

/-!
# From a shell address to a normalized collision block

Each dyadic radius is selected once. A whole address table, including its
padding and unused slots, is charged at the largest possible weight on
that shell. The zero Fourier mode is never sampled.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

def binarySize (n : ℕ) := 2 ^ Nat.clog 2 n

instance binarySize_neZero (n : ℕ) : NeZero (binarySize n) := by unfold binarySize; infer_instance

theorem binarySize_ge (n : ℕ) : n ≤ binarySize n := Nat.le_pow_clog (by decide) _

def capacity (m : ℕ) := binarySize (4096*m^3)

instance capacity_neZero (m : ℕ) : NeZero (capacity m) := by unfold capacity; infer_instance

abbrev TransferCoins (m : ℕ) :=
  Fin (binarySize (shellCount (2*m))) × Fin (capacity m)

def fullRank (r : ℕ) : FullSlot r ≃ Fin ((4*r)^3) := finFunctionFinEquiv

def narrowRank (r : ℕ) (B : ℝ) :
    NarrowSlot r B ≃ Fin (3*(2*((4*r)^2 * offsetCount r B))) :=
  (Equiv.prodCongr (Equiv.refl _) ((Equiv.prodCongr finTwoEquiv.symm
    ((Equiv.prodCongr finFunctionFinEquiv (Equiv.refl _)).trans finProdFinEquiv)).trans
    finProdFinEquiv)).trans finProdFinEquiv

theorem slot_capacity {r m : ℕ} (hr : 0 < r) (hm : r ≤ 2*m) {B : ℝ} (hB : 0 ≤ B) :
    slotCount r B ≤ capacity m := by
  apply le_trans _ (binarySize_ge _)
  have hh := (slotCount_le hr hB).trans
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num))
  have h : slotCount r B ≤ 288 * r^3 := by exact_mod_cast hh
  exact (h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hm 3))).trans
    (by rw [mul_pow, ← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (by decide))

theorem shell_radius_le {m : ℕ} (hm : 1 ≤ m) (j : Fin (shellCount (2*m))) :
    2^j.val ≤ 2*m := by
  apply Nat.pow_le_of_le_log (by omega)
  exact Nat.le_of_lt_succ j.isLt

theorem low_scale {ι : Type*} (E : ι → ℝ) (w a : ℝ) (X : Matrix ι ι ℂ) :
    low E w (a • X) = a • low E w X := by
  ext i j
  simp [low_apply, smul_ite]

namespace Kick

variable {n m g : ℕ}

theorem sum_layer (d : Kick n) (c : Lattice → ℂ) (hc : c 0 = 0) :
    (∑ j : Fin (shellCount (2*m)), (d.layer (2^j.val) c : Op n m g)) =
      edgeOp d.delta c := by
  unfold layer edgeOp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro v hv
  by_cases hn : v = 0
  · simp [hn, hc]
  obtain ⟨hj,h₁,h₂⟩ := shell_index hn (mem_cube.mp hv)
  let i : Fin (shellCount (2*m)) := ⟨Nat.log 2 (boxRadius v), hj⟩
  rw [Finset.sum_eq_single i]
  · exact ite_eq_left ⟨h₁,h₂⟩
  · intro k _ hk
    apply ite_eq_right
    rintro ⟨hl, hu⟩
    apply hk
    exact Fin.ext (Nat.log_eq_of_pow_le_of_lt_pow hl (by rw [pow_succ']; exact hu)).symm
  · simp

theorem layer_scale (d : Kick n) (r : ℕ) (c : Lattice → ℂ) (a : ℝ) :
    (d.layer r (fun v => a • c v) : Op n m g) = a • d.layer r c := by
  unfold layer
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro v _
  split
  · exact smul_assoc a (c v) _
  · exact (smul_zero _).symm

variable {α : Type*} [Fintype α] [Nonempty α] (d : Kick n) (p : Parameters)
  (c : Lattice → ℂ) (hc : ∀ v, ‖c v‖ ≤ weight p v) (κ w : ℝ)
  {r : ℕ} (hr : 0 < r) {u : ℝ} (hu : 0 < u)
  (hmass : Fintype.card α * (1 / (p.side * (r:ℝ)^2)) ≤ u)

include hc hr hu hmass in
theorem shell_amplitude (y : Config n m g) (v : Lattice) (hv : d.legal κ w r y v) :
    ‖((Fintype.card α : ℝ) / u) • c v‖ ≤ 1 := by
  rw [norm_smul, Real.norm_of_nonneg (by positivity), div_mul_eq_mul_div, div_le_one hu]
  exact (mul_le_mul_of_nonneg_left ((hc v).trans (weight_le_radius p hr hv.2.1))
    (Nat.cast_nonneg _)).trans hmass

def singleShell (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y)) :
    Scaled (Config n m g) α u (low (energy κ) w (d.layer r c)) :=
  let f (v : Lattice) := ((Fintype.card α : ℝ) / u) • c v
  let hf := d.shell_amplitude (m := m) (g := g) p c hc κ w hr hu hmass
  ⟨(d.transfer κ w r a).path (fun _ => f) hf, by
    rw [Channel.matrix, d.raw_path_eq κ w r a f hf]
    unfold f
    rw [layer_scale, low_scale, smul_smul, smul_smul,
      show u * (Fintype.card α : ℝ)⁻¹ * (Fintype.card α / u) = 1 by field_simp,
      one_smul]⟩

end Kick
end CoulombDynamics.Leaf
