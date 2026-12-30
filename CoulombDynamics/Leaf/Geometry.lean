module

public import CoulombDynamics.Leaf.SlotMath

/-!
# Collision geometry on the two addressed records

The boundary and kinetic tests use only the input momentum at each
active endpoint. The second momentum is ignored for source terms.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {n m g : ℕ}

theorem moves_updated (x : Config n m g) (d : Fin n → Lattice) :
    Moves d (updated d x) x ↔ ∀ i, boxRadius (idx (x i).1 + d i) ≤ m := by
  constructor
  · intro h i
    rw [← (h i).2]
    exact boxRadius_idx_le _
  · intro h
    have he (i : Fin n) := (exists_idx _).mpr (boxRadius_le_iff.mp (h i))
    choose p hp using he
    have hu : Moves d (fun i => (p i,(x i).2)) x := fun i => ⟨rfl,hp i⟩
    rw [updated_eq hu]
    exact hu

theorem moves_pair (x : Config n m g) (i j : Fin n) (hij : i ≠ j) (v : Lattice) :
    Moves ((electronKick i j).delta v) (updated ((electronKick i j).delta v) x) x ↔
      boxRadius (idx (x i).1 + v) ≤ m ∧ boxRadius (idx (x j).1 - v) ≤ m := by
  rw [moves_updated]
  constructor
  · intro h
    exact ⟨by simpa [electronKick,kick,hij] using h i,
      by simpa [electronKick,kick,hij.symm,sub_eq_add_neg] using h j⟩
  · rintro ⟨hi,hj⟩ k
    by_cases h : k = i
    · subst k
      simpa [electronKick,kick,hij] using hi
    by_cases h' : k = j
    · subst k
      simpa [electronKick,kick,hij.symm,sub_eq_add_neg] using hj
    simpa [electronKick,kick,h,h'] using boxRadius_idx_le (x k).1

theorem moves_source (x : Config n m g) (i : Fin n) (v : Lattice) :
    Moves ((sourceKick i).delta v) (updated ((sourceKick i).delta v) x) x ↔
      boxRadius (idx (x i).1 + v) ≤ m := by
  rw [moves_updated]
  constructor
  · intro h
    simpa [sourceKick,kick] using h i
  · intro h k
    by_cases he : k = i
    · subst k
      simpa [sourceKick,kick] using h
    simpa [sourceKick,kick,he] using boxRadius_idx_le (x k).1

structure Geometry where
  pair : Bool
  left : Lattice
  right : Lattice

namespace Geometry

def axis (a : Geometry) := if a.pair then a.left - a.right else a.left + a.left

def factor (a : Geometry) : ℝ := if a.pair then 2 else 4

def changeSq (a : Geometry) (v : Lattice) := Model.sq (relativeOut a.axis v) - Model.sq a.axis

def gap (a : Geometry) (κ : ℝ) (v : Lattice) := κ * a.changeSq v / a.factor

def test (a : Geometry) (m r : ℕ) (κ w : ℝ) (v : Lattice) :=
  boxRadius v ≤ 2*m ∧ r ≤ boxRadius v ∧ boxRadius v < 2*r ∧
    (boxRadius (a.left+v) ≤ m ∧ (a.pair → boxRadius (a.right-v) ≤ m)) ∧
    |a.gap κ v| ≤ w^2

def electron (x : Config n m g) (i j : Fin n) : Geometry :=
  ⟨true,idx (x i).1,idx (x j).1⟩

def source (x : Config n m g) (i : Fin n) : Geometry :=
  ⟨false,idx (x i).1,0⟩

variable {i j : Fin n} {x y : Config n m g} {v : Lattice}

theorem gap_pair (κ : ℝ) (hij : i ≠ j) (h : Moves ((electronKick i j).delta v) y x) :
    (electron x i j).gap κ v = energy κ y - energy κ x := by
  change κ * (Model.sq (relativeOut (pairRelative i j x) v) - Model.sq (pairRelative i j x)) /
    2 = _
  rw [pair_gap κ hij h]
  ring

theorem gap_source (κ : ℝ) (h : Moves ((sourceKick i).delta v) y x) :
    (source x i).gap κ v = energy κ y - energy κ x := by
  change κ * (Model.sq (relativeOut (sourceRelative i x) v) - Model.sq (sourceRelative i x)) /
    4 = _
  rw [source_gap κ h]
  ring

theorem test_pair (κ w : ℝ) (r : ℕ) (hij : i ≠ j) :
    (electron x i j).test m r κ w v ↔ (electronKick i j).legal κ w r x v := by
  rw [test,Kick.legal,mem_cube]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have ht := moves_pair x i j hij v
  by_cases h : Moves ((electronKick i j).delta v) (updated ((electronKick i j).delta v) x) x
  · rw [gap_pair κ hij h]
    simp [electron,h, (ht.mp h).1,(ht.mp h).2]
  · simp [electron,h,mt ht.mpr h]

theorem test_source (κ w : ℝ) (r : ℕ) :
    (source x i).test m r κ w v ↔ (sourceKick i).legal κ w r x v := by
  rw [test,Kick.legal,mem_cube]
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  apply and_congr_right
  intro _
  have ht := moves_source x i v
  by_cases h : Moves ((sourceKick i).delta v) (updated ((sourceKick i).delta v) x) x
  · rw [gap_source κ h]
    simp [source,h,ht.mp h]
  · simp [source,h,mt ht.mpr h]

end Geometry
end CoulombDynamics.Leaf
