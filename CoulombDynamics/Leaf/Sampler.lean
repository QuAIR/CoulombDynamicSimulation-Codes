module

public import CoulombDynamics.Leaf.Layer

/-!
# Binary shell and window samplers

One common register accepts either a full cube address or a signed-axis
address. A separate register chooses the dyadic shell. All padding is
included before normalizing the block.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

namespace Kick

variable {n m g r : ℕ} (d : Kick n) (p : Parameters)
  (c : Lattice → ℂ) (hc : ∀ v, ‖c v‖ ≤ weight p v) (κ w : ℝ)

def fixedShell {α : Type*} [Fintype α] [Nonempty α]
    (hr : 0 < r) {u : ℝ} (hu : 0 < u)
    (hmass : Fintype.card α * (1 / (p.side * (r:ℝ)^2)) ≤ u)
    (ha : Fintype.card α ≤ capacity m) {k : ℕ} (e : α ≃ Fin k)
    (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y)) :
    Scaled (Config n m g) (Fin (capacity m)) (2*u)
      (low (energy κ) w (d.layer r c)) :=
  let he : Fintype.card α = k := (Fintype.card_congr e).trans (Fintype.card_fin _)
  (d.singleShell p c hc κ w hr hu hmass a).balanced e (he ▸ Fintype.card_pos)
    (he ▸ ha)

def CoversWindow (u : Config n m g → Lattice) :=
  ∀ y v, d.legal κ w r y v → Candidate (u y) r ((p.side*w)^2) v

def windowShell (hr : 0 < r) (hr' : r ≤ 2*m) (hw : 1 ≤ w)
    (u : Config n m g → Lattice) (hu : d.CoversWindow (r := r) p κ w u) :
    Scaled (Config n m g) (Fin (capacity m)) (2*(576*w))
      (low (energy κ) w (d.layer r c)) := by
  let B := (p.side*w)^2
  have hm := padded_shell_mass p hr hw
  have ha := slot_capacity hr hr' (_root_.sq_nonneg (p.side*w))
  have hpos : 0 < 576*w := by positivity
  letI : NeZero (4*r) := ⟨by omega⟩
  by_cases hb : (p.side*w)^2 < (r:ℝ)^2
  · letI : NeZero (offsetCount r B) := ⟨Nat.succ_ne_zero _⟩
    rw [slotCount, ite_eq_left hb] at ha hm
    exact d.fixedShell p c hc κ w hr hpos hm ha (narrowRank r B) (d.narrow κ w r B u hr hb hu)
  · rw [slotCount, ite_eq_right hb] at ha hm
    exact d.fixedShell p c hc κ w hr hpos hm ha (fullRank r) (d.full κ w r)

theorem bareMass (p : Parameters) (_hr : 0 < r) (hr' : r ≤ 2*m) :
    Fintype.card (FullSlot r) * (1 / (p.side * (r:ℝ)^2)) ≤ 128 * p.cutoff m := by
  have hs := p.side_pos
  have h : (r : ℝ) ≤ 2*m := by exact_mod_cast hr'
  rw [full_card, Parameters.cutoff]
  push_cast
  field_simp
  nlinarith

def bareShell (hr : 0 < r) (hr' : r ≤ 2*m) :
    Scaled (Config n m g) (Fin (capacity m)) (2*(128 * p.cutoff m))
      (d.layer r c) := by
  letI : NeZero (4*r) := ⟨by omega⟩
  have hm : 0 < m := by omega
  have hp : 0 < 128 * p.cutoff m :=
    mul_pos (by norm_num) (div_pos (Nat.cast_pos.mpr hm) p.side_pos)
  have hs : Fintype.card (FullSlot r) ≤ capacity m := by
    have ha := slot_capacity hr hr' (_root_.sq_nonneg (r:ℝ))
    simpa [slotCount] using ha
  have he : ∀ X : Op n m g, low (energy 0) 0 X = X := by
    intro X
    ext
    simp [low_apply, energy]
  exact (d.fixedShell p c hc 0 0 hr hp (bareMass p hr hr') hs
    (fullRank r) (d.full 0 0 r)).cast rfl (he _)

theorem amplitude_zero (p : Parameters) {c : Lattice → ℂ} (hc : ∀ v, ‖c v‖ ≤ weight p v) :
    c 0 = 0 := norm_eq_zero.mp (le_antisymm (by simpa using hc 0) (norm_nonneg _))

def filtered (hm : 1 ≤ m) (hw : 1 ≤ w) (u : Config n m g → Lattice)
    (hu : ∀ r, d.CoversWindow (r := r) p κ w u) :
    Scaled (Config n m g) (TransferCoins m) (4 * bareScale m * w)
      (low (energy κ) w (edgeOp d.delta c)) := by
  let J := shellCount (2*m)
  letI : NeZero J := ⟨(shellCount_pos _).ne'⟩
  let Z (j : Fin J) : Op n m g := low (energy κ) w (d.layer (2^j.val) c)
  let B (j : Fin J) : Scaled (Config n m g) (Fin (capacity m)) (2*(576*w)) (Z j) :=
    d.windowShell p c hc κ w (by positivity) (shell_radius_le hm j) hw u (hu _)
  refine (Scaled.binarySelect B (Equiv.refl _) (shellCount_pos _) (binarySize_ge _)).cast ?_ ?_
  · unfold J bareScale
    ring
  · unfold Z
    rw [← low_sum, sum_layer _ _ (amplitude_zero p hc)]

def bare (hm : 1 ≤ m) :
    Scaled (Config n m g) (TransferCoins m)
      (512 * shellCount (2*m) * p.cutoff m) (edgeOp d.delta c) := by
  let J := shellCount (2*m)
  letI : NeZero J := ⟨(shellCount_pos _).ne'⟩
  let Z (j : Fin J) : Op n m g := d.layer (2^j.val) c
  let B (j : Fin J) : Scaled (Config n m g) (Fin (capacity m))
      (2*(128 * p.cutoff m)) (Z j) :=
    d.bareShell p c hc (by positivity) (shell_radius_le hm j)
  refine (Scaled.binarySelect B (Equiv.refl _) (shellCount_pos _) (binarySize_ge _)).cast ?_ ?_
  · unfold J
    ring
  · exact sum_layer _ _ (amplitude_zero p hc)

end Kick
end CoulombDynamics.Leaf
