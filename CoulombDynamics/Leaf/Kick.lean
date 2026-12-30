module

public import CoulombDynamics.Leaf.Transfer

/-!
# Truncated translations in a reversible address slot

The computed update is used only after exact range checks. The signed
integer displacement test eliminates all overflow and preserves spins.
Swapping the input and output reverses the transfer exactly.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {n m g : ℕ}

/-- A total data update. Only columns passing the exact Moves test are retained. -/
def updated (d : Fin n → Lattice) (x : Config n m g) : Config n m g :=
  fun i => (fun k =>
    ⟨(idx (x i).1 k + d i k + m).toNat % (2*m+1), Nat.mod_lt _ (by omega)⟩, (x i).2)

theorem updated_eq {d : Fin n → Lattice} {x y : Config n m g} (h : Moves d x y) :
    updated d y = x := by
  funext i
  apply Prod.ext
  · funext k
    apply Fin.ext
    change (idx (y i).1 k + d i k + m).toNat % (2*m+1) = _
    have he := congrFun (h i).2 k
    rw [Pi.add_apply] at he
    rw [← he, idx]
    simp [Nat.mod_eq_of_lt ((x i).1 k).isLt]
  · exact (h i).1.symm

structure Kick (n : ℕ) where
  delta : Lattice → Fin n → Lattice
  neg : ∀ v, delta (-v) = -(delta v)

def electronKick (i j : Fin n) : Kick n where
  delta v := kick i v - kick j v
  neg v := by simp only [kick_neg]; abel

def sourceKick (i : Fin n) : Kick n where
  delta := kick i
  neg := kick_neg i

namespace Kick

variable (d : Kick n) (κ w : ℝ) (r : ℕ)

def legal (y : Config n m g) (v : Lattice) :=
  v ∈ cube (2*m) ∧ r ≤ boxRadius v ∧ boxRadius v < 2*r ∧
    Moves (d.delta v) (updated (d.delta v) y) y ∧
    |energy κ (updated (d.delta v) y) - energy κ y| ≤ w^2

theorem reverse {y : Config n m g} {v : Lattice} (h : d.legal κ w r y v) :
    d.legal κ w r (updated (d.delta v) y) (-v) := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
  have hh := (moves_reverse _ _ _).mpr h₄
  rw [legal, d.neg, updated_eq hh, abs_sub_comm]
  exact ⟨by simpa using h₁, by simpa using h₂, by simpa using h₃, hh, h₅⟩

theorem retreat {y : Config n m g} {v : Lattice} (h : d.legal κ w r y v) :
    updated (d.delta (-v)) (updated (d.delta v) y) = y := by
  rw [d.neg]
  exact updated_eq ((moves_reverse _ _ _).mpr h.2.2.2.1)

def transfer {α : Type*} (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y)) :
    Transfer (Config n m g) α where
  legal := d.legal κ w r
  address := a
  next y v := updated (d.delta v) y
  reverse _ _ := d.reverse κ w r
  retreat _ _ := d.retreat κ w r

def full (y : Config n m g) : Addresses (FullSlot r) (d.legal κ w r y) where
  pack v h := packFull v h.2.2.1
  read := readFull
  read_pack v h := read_packFull v h.2.2.1


def narrow (B : ℝ) (u : Config n m g → Lattice) (hr : 0 < r) (hB : B < (r:ℝ)^2)
    (hc : ∀ y v, d.legal κ w r y v → Candidate (u y) r B v) (y : Config n m g) :
    Addresses (NarrowSlot r B) (d.legal κ w r y) where
  pack v h := packNarrow (hc y v h) hr hB
  read := readNarrow (u y)
  read_pack v h := read_packNarrow (hc y v h) hr hB

theorem legal_eq (x y : Config n m g) (v : Lattice) (h : v ∈ cube (2*m)) :
    d.legal κ w r y v ∧ updated (d.delta v) y = x ↔
      (r ≤ boxRadius v ∧ boxRadius v < 2*r) ∧
      |energy κ x - energy κ y| ≤ w^2 ∧ Moves (d.delta v) x y := by
  constructor
  · rintro ⟨⟨_,h₁,h₂,h₃,h₄⟩,rfl⟩
    exact ⟨⟨h₁,h₂⟩, h₄, h₃⟩
  · rintro ⟨⟨h₁,h₂⟩,h₃,h₄⟩
    rw [legal, updated_eq h₄]
    exact ⟨⟨h,h₁,h₂,h₄,h₃⟩,rfl⟩

def layer (c : Lattice → ℂ) : Op n m g :=
  ∑ v ∈ cube (2*m), if r ≤ boxRadius v ∧ boxRadius v < 2*r then c v • shift (d.delta v) else 0

variable {α : Type*} [Fintype α]
  (a : ∀ y : Config n m g, Addresses α (d.legal κ w r y))

theorem raw_path_eq (f : Lattice → ℂ)
    (hf : ∀ y : Config n m g, ∀ v, d.legal κ w r y v → ‖f v‖ ≤ 1) :
    ((d.transfer κ w r a).path (fun _ => f) hf).raw =
      low (energy κ) w (d.layer r f) := by
  classical
  ext x y
  rw [Transfer.raw_path (d.transfer κ w r a) (fun _ => f) hf (cube (2*m)) (fun _ _ h => h.1), low_apply, layer, Matrix.sum_apply]
  simp only [transfer]
  by_cases he : |energy κ x - energy κ y| ≤ w^2
  · rw [ite_eq_left he]
    apply Finset.sum_congr rfl
    intro v hv
    simp only [d.legal_eq κ w r x y v hv]
    by_cases hs : r ≤ boxRadius v ∧ boxRadius v < 2*r
    · by_cases hm : Moves (d.delta v) x y <;> simp [hs, he, Matrix.smul_apply, shift_apply, hm]
    · simp [hs]
  · rw [ite_eq_right he]
    apply Finset.sum_eq_zero
    intro v hv
    simp only [d.legal_eq κ w r x y v hv]
    simp [he]

end Kick
end CoulombDynamics.Leaf
