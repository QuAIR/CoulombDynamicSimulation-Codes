module

public import CoulombDynamics.Partition.Groups

/-!
# Simultaneous recovery on the actual internal groups

Every item uses the same binary field and the same register sizes. The
operator can be applied with an arbitrary reference, including the leaf
windows that were held aside for this split.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open ColorWord Seed Real
open scoped Matrix Matrix.Norms.L2Operator Kronecker Classical

variable {N Q P d warm S w : ℕ} {ξ T : ℝ}

def commonField (N Q : ℕ) := chosen (requirement (2 * N) (maxColors Q) Q)

theorem commonField_size (N Q : ℕ) (s : ℕ) (hs : s ≤ 2 * N) :
    requirement s (maxColors Q) Q ≤ 2 ^ (commonField N Q).digits :=
  (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hs)).trans (chosen_large _)

theorem commonField_addresses (N Q : ℕ) [NeZero Q] :
    2 * N ≤ 2 ^ (commonField N Q).digits := by
  have hm : 0 < maxColors Q := by unfold maxColors peak; exact NeZero.pos _
  exact (Nat.le_mul_of_pos_right _ hm).trans
    ((Nat.le_mul_of_pos_right _ (by positivity)).trans (commonField_size N Q _ le_rfl))

namespace GroupSpec

variable [NeZero Q] (g : GroupSpec N)

def key (Q : ℕ) [NeZero Q] : g.sites ↪ (commonField N Q).carrier :=
  (commonField N Q).address g.address (commonField_addresses N Q)

def item (Q P : ℕ) [NeZero Q] (T : ℝ) :=
  (commonField N Q).nodeItem Q P (g.key Q) g.nominal T g.table

theorem item_width (P : ℕ) (T : ℝ) : (g.item Q P T).width = g.width := g.width_eq.symm

theorem item_valid (h : g.Valid Q P ξ T) (hi : g.internal Q) (hP : 1 ≤ P)
    (hQ : 4 ≤ Q) (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256)
    (hT : 0 ≤ T) (ht : T ≤ step Q) (hw : g.width ≤ w) :
    Item.Valid (amplitude Q) (nodeAllowance Q (maxColors Q)) w (g.item Q P T) := by
  apply (commonField N Q).nodeItem_valid (g.key Q).injective h.smooth h.bounded
    hP hQ hξ hξ' hT ht ((g.internal_iff Q).mp hi) h.load
  · exact commonField_size _ _ _ (g.width_eq ▸ g.width_le)
  · exact_mod_cast (show ⌊2 * g.nominal⌋₊ ≤ w from g.width_eq ▸ hw)

end GroupSpec

/-- Physical input with local activations at one static split. -/
def batchInput (Q : ℕ) (gs : List Item) := (Item.assemble (amplitude Q) gs).input

def batchOutput (Q warm S : ℕ) (gs : List Item) :=
  if warm = 0 then Item.reserved gs (amplitude Q) (slack Q) S * batchInput Q gs
  else (Item.assemble (amplitude Q) gs).output

def batchTarget (Q : ℕ) (gs : List Item) := (Item.assemble (amplitude Q) gs).target

/-- Exact local error including both the rejection of bad colorings and the
three threshold bypasses. The cutoff excludes the case of a zero denominator
in the exponential tail, even for a list with no internal groups. -/
theorem node_batch_error [NeZero Q] (gs : List (GroupSpec N))
    (h : Geometry Q N d warm S w) (hs : ¬(warm = 0 ∧ S < Q ^ 3))
    (hQ : 128 ≤ Q) (hN : 0 < N) (hP : 1 ≤ P)
    (hξ : 0 ≤ ξ) (hξ' : ξ ≤ 1 / 256) (hT : 0 ≤ T) (ht : T ≤ step Q)
    (hw : (gs.map GroupSpec.width).sum ≤ S)
    (hg : ∀ g ∈ gs, g.Valid Q P ξ T ∧ g.internal Q ∧ g.width ≤ w)
    (R : Type*) [Fintype R] [DecidableEq R] :
    let items := gs.map fun g => g.item Q P T
    ‖batchOutput Q warm S items ⊗ₖ (1 : Matrix R R ℂ) -
      batchTarget Q items ⊗ₖ (1 : Matrix R R ℂ)‖ ≤ 10 * N * exp (-(Q : ℝ) / 4) := by
  let items := gs.map fun g => g.item Q P T
  have hi : (items.map Item.width).sum ≤ S := by
    simpa [items, Function.comp_def, GroupSpec.item_width] using hw
  have hp : ∀ i ∈ items, 0 < i.width := by
    intro i hmem
    obtain ⟨g, hgroup, rfl⟩ := List.mem_map.mp hmem
    rw [GroupSpec.item_width]
    exact g.width_pos (by omega : 0 < Q) (hg g hgroup).1
  have hv : ∀ i ∈ items,
      Item.Valid (amplitude Q) (nodeAllowance Q (maxColors Q)) (max 1 w : ℕ) i := by
    intro i hmem
    obtain ⟨g, hgroup, rfl⟩ := List.mem_map.mp hmem
    obtain ⟨hval, hint, hwidth⟩ := hg g hgroup
    exact g.item_valid hval hint hP (by omega) hξ hξ' hT ht
      (hwidth.trans (le_max_right _ _))
  apply reference_error _ _ R
  refine le_trans ?_ (packed_rate hQ hN)
  have hη := nodeAllowance_slack hQ
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast (show 1 ≤ Q by omega)
  rw [batchOutput, batchTarget]
  split
  · rename_i h0
    subst warm
    have hr : (Q : ℝ) ^ 3 * ↑(max 1 w) ≤ S := by
      rw [Nat.cast_max, Nat.cast_one, mul_max_of_nonneg _ _ (by positivity), mul_one]
      exact max_le (by exact_mod_cast (not_lt.mp (fun hl => hs ⟨rfl, hl⟩) : Q ^ 3 ≤ S))
        h.packed_ratio
    exact packed_batch_error items (by omega) (nodeAllowance_nonneg _ _) hη
      (by positivity) hr hi h.size hp hv
  · have hη' : nodeAllowance Q (maxColors Q) ≤ 1 := hη.trans
      (by rw [div_le_iff₀ (by positivity)]; linarith)
    exact (full_batch_error items (by omega) (nodeAllowance_nonneg _ _) hη' hi h.size hp hv).trans
      (le_add_of_nonneg_right (by positivity))

end CoulombDynamics.Partition
