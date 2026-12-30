module

public import CoulombDynamics.Partition.Geometry
public import CoulombDynamics.Partition.SeedSignal

/-!
# Record groups and their exact child requests

A group carries its original record addresses and the product of the
palette sizes along its path. Its slot width and rejection test are
integer computations. Descending preserves the original addresses even
when the records occupy different physical slots after routing.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition

open ColorWord Finset
open scoped Matrix Matrix.Norms.L2Operator Classical

structure GroupSpec (N : ℕ) where
  sites : Type
  data : Type
  [sitesFinite : Fintype sites]
  [dataFinite : Fintype data]
  [sitesEq : DecidableEq sites]
  [dataEq : DecidableEq data]
  address : sites ↪ Fin (2 * N)
  den : ℕ
  den_pos : 0 < den
  table : Table sites data

attribute [instance] GroupSpec.sitesFinite GroupSpec.dataFinite GroupSpec.sitesEq GroupSpec.dataEq

namespace GroupSpec

variable {N Q P b w : ℕ} {ξ T : ℝ} (g : GroupSpec N)

def nominal : ℝ := N / (g.den : ℝ)
def width : ℕ := 2 * N / g.den

def internal (Q : ℕ) : Prop := 64 * Q * maxColors Q * g.den ≤ N

abbrev Valid (Q P : ℕ) (ξ T : ℝ) : Prop := Admissible Q P g.nominal ξ T g.table

theorem width_eq : g.width = ⌊2 * g.nominal⌋₊ := by
  rw [width, nominal, ← mul_div_assoc, Nat.floor_div_natCast]
  norm_cast
  rw [Nat.floor_natCast]

theorem internal_iff (Q : ℕ) :
    g.internal Q ↔ 64 * Q * maxColors Q ≤ g.nominal := by
  have hp := g.den_pos
  rw [internal, nominal, le_div_iff₀ (by positivity)]
  norm_cast

theorem width_le : g.width ≤ 2 * N := Nat.div_le_self _ _

theorem width_pos (hQ : 0 < Q) (h : g.Valid Q P ξ T) : 0 < g.width := by
  rw [g.width_eq]
  exact slots_pos hQ h.scale

theorem width_leaf (hl : ¬g.internal Q) : g.width < leafWidth Q := by
  rw [g.width_eq]
  exact leaf_slots (by unfold nominal; positivity) (lt_of_not_ge (mt (g.internal_iff Q).mpr hl))

theorem record_count (h : g.Valid Q P ξ T) : Fintype.card g.sites ≤ g.width :=
  g.width_eq.symm ▸ h.fits

theorem den_bound (hQ : 0 < Q) (h : g.Valid Q P ξ T) : g.den ≤ N := by
  have hp := g.den_pos
  have hq : 1 ≤ (Q : ℝ) := by exact_mod_cast hQ
  have h1 : 1 ≤ g.nominal := le_trans (by linarith) h.scale
  rw [nominal, le_div_iff₀ (by positivity), one_mul] at h1
  exact_mod_cast h1

def restrict [NeZero b] (c : g.sites → ZMod b) (j : ZMod b) : GroupSpec N where
  sites := Fiber c j
  data := g.data
  address := (Function.Embedding.subtype _).trans g.address
  den := g.den * b
  den_pos := Nat.mul_pos g.den_pos (NeZero.pos _)
  table := child g.table c j

variable [NeZero b] (c : g.sites → ZMod b) (j : ZMod b)

theorem nominal_restrict : (g.restrict c j).nominal = g.nominal / b := by
  simp [restrict, nominal, div_div]

theorem width_restrict : (g.restrict c j).width = g.width / b := by
  rw [width_eq, nominal_restrict, child_slots, ← width_eq]

theorem width_restrict_le (hQ : 0 < Q) (hs : g.width ≤ w) (hb : 32 * Q ≤ b) :
    (g.restrict c j).width ≤ w / (32 * Q) := by
  rw [width_eq, nominal_restrict]
  exact Geometry.child_width hQ (g.width_eq ▸ hs) hb

theorem total_width :
    ∑ j, (g.restrict c j).width ≤ g.width := by
  simp only [g.width_restrict, sum_const, card_univ, ZMod.card, smul_eq_mul]
  exact Nat.mul_div_le _ _

theorem reject_iff (Q : ℕ) :
    Load.rejected Q (g.nominal / b) c ↔
      ∃ j, Load.tooMany Q N (g.den * b) (Fintype.card (g.restrict c j).sites) := by
  have hp := Nat.mul_pos g.den_pos (NeZero.pos b)
  simp only [nominal, div_div, ← Nat.cast_mul, Load.rejected_iff _ _ _ hp]
  exact exists_congr fun k => by
    change Load.tooMany Q N _ _ ↔ Load.tooMany Q N _ (Fintype.card (Fiber c k))
    rw [fiber_card]

theorem valid_restrict (h : g.Valid Q P ξ T) (hQ : 0 < Q) (hξ : 0 ≤ ξ)
    (hs : g.internal Q) (hb : b ≤ maxColors Q)
    (hc : ¬Load.rejected Q (g.nominal / b) c) :
    (g.restrict c j).Valid Q P ξ T := by
  rw [Valid, nominal_restrict]
  exact h.descend hξ hQ ((g.internal_iff _).mp hs) c (NeZero.pos _) hb hc j

end GroupSpec

end CoulombDynamics.Partition
