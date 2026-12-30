module

public import CoulombDynamics.Leaf.Spectators

/-!
# Momentum changes inside the selected cache

The displacements touch only the two selected endpoints. Re-encoding
zero displacement gives the original state, even at a cutoff face.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Frame CoulombDynamics.Model

variable {α σ V : Type*} {n m g : ℕ} {pack : Label n σ → V} {s : Finset V}

open scoped Classical

def impulse (u : α) (v : Lattice) : α → Lattice :=
  fun j => if j = u then v else 0

@[simp] theorem impulse_zero (u : α) : impulse u 0 = 0 := by
  funext j
  simp [impulse]

def displace (x : α → Lattice) (e : α × α) (pair : Bool) (v : Lattice) :=
  x + (impulse e.1 v - if pair then impulse e.2 v else 0)

@[simp] theorem displace_zero (x : α → Lattice) (e : α × α) (pair : Bool) :
    displace x e pair 0 = x := by simp [displace]

theorem kick_zero_vector (i : Fin n) : kick i 0 = 0 := by
  funext j
  simp [kick]

theorem updated_moves_zero (x : Config n m g) : Moves 0 (updated 0 x) x := by
  rw [moves_updated]
  simpa using fun i => boxRadius_idx_le (x i).1

theorem Geometry.electron_moves (κ w B : ℝ) (on : Bool) (z : Lattice → Polar)
    (x : Config n m g) (i j : Fin n) (hij : i ≠ j) (t : TransferCoins m) :
    let a := (electron x i j).impact κ w B on z t
    Moves ((electronKick i j).delta a.shift) (a.answer (electronKick i j) x t).data x := by
  dsimp only [Impact.answer]
  rcases (electron x i j).shift_fits κ w B on z t with h|h
  · rw [h]
    simpa [electronKick,kick_zero_vector] using updated_moves_zero x
  · exact ((test_pair κ w _ hij).mp h).2.2.2.1

theorem Geometry.source_moves (κ w B : ℝ) (on : Bool) (z : Lattice → Polar)
    (x : Config n m g) (i : Fin n) (t : TransferCoins m) :
    let a := (source x i).impact κ w B on z t
    Moves ((sourceKick i).delta a.shift) (a.answer (sourceKick i) x t).data x := by
  dsimp only [Impact.answer]
  rcases (source x i).shift_fits κ w B on z t with h|h
  · rw [h]
    simpa [sourceKick,kick_zero_vector] using updated_moves_zero x
  · exact ((test_source κ w _).mp h).2.2.2.1

namespace Lookup

variable (L : Lookup α pack s)

def pull (d : Fin n → Lattice) : α → Lattice :=
  fun u => if L.selected u then Sum.elim d (fun _ => 0) (L.read u) else 0

theorem velocity_moves {d : Fin n → Lattice} {x y : Config n m g} (h : Moves d y x) :
    L.velocity y = L.velocity x + L.pull d := by
  funext i
  by_cases hi : L.selected i
  · cases he : L.read i with
    | inl j => simp [velocity,pull,hi,he,(h j).2]
    | inr a => simp [velocity,pull,hi,he]
  · simp [velocity,pull,hi]

theorem pull_sub (d e : Fin n → Lattice) : L.pull (d-e) = L.pull d - L.pull e := by
  funext i
  by_cases hi : L.selected i <;> cases he : L.read i <;> simp [pull,hi,he]

theorem pull_kick {u : α} (hu : L.selected u) {i : Fin n} (hi : L.read u = .inl i)
    (v : Lattice) : L.pull (kick i v) = impulse u v := by
  funext j
  by_cases h : j = u
  · subst j
    simp [pull,impulse,hu,hi]
  by_cases hj : L.selected j
  · cases he : L.read j with
    | inl k =>
      have hk : k ≠ i := fun hh => h (L.unique_selected hj hu (by rw [he,hi,hh]))
      simp [impulse,pull,h,hj,he,kick,hk]
    | inr => simp [impulse,pull,h,hj,he]
  · simp [impulse,pull,h,hj]

end Lookup
end CoulombDynamics.Leaf
