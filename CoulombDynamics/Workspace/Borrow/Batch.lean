module

public import CoulombDynamics.Workspace.Borrow.Payload

/-!
# Legal child requests for each interpolation branch
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow

open Execution Matrix Function.Embedding CoulombDynamics.Partition
open CoulombDynamics.Partition.ColorWord
open scoped Classical Matrix.Norms.L2Operator
set_option synthInstance.maxSize 65536
set_option maxHeartbeats 1400000

variable {n S w m g Q P b K M : ℕ} {σ R : Type} [Fintype σ] [NeZero b]
    (A : Payload n m g w σ) (D : Seed.BinaryField)
    (hb : b ≤ M) (z : Packed n σ → D.carrier) (i : Fin K) (j : ZMod b)
    (r : Tags (D.Coords Q P) K)

namespace Payload

def batch : Window.Span (Packed n σ) :=
  (catalog n A.order).span (qualified D Q P w hb z i j) (controls D b Q P K w z r) b

theorem count (hd : b < 2^D.digits) (hw : total n σ < 2^w) :
    (A.batch D hb z i j r).count =
      if accepted D b Q P z i r then Load.count (actualColors D b Q P z r.1.1) j else 0 := by
  exact ((catalog n A.order).count _ _).trans (qualified_load D hb hd hw z i j r)

theorem selected_range (hd : b < 2^D.digits) (hw : total n σ < 2^w)
    (hr : accepted D b Q P z i r) (v : Packed n σ) :
    v ∈ Set.range (A.batch D hb z i j r).e ↔ actualColors D b Q P z r.1.1 v = j := by
  rw [batch,Directory.span,Directory.entry_range,qualified_test D hb hd hw,Chosen,and_iff_right hr]

theorem fits (hd : b < 2^D.digits) (hw : total n σ < 2^w)
    (hz : 64*Q*b ≤ total n σ) :
    (A.batch D hb z i j r).count ≤ capacity D b Q P z i r := by
  rw [A.count D hb z i j r hd hw,capacity]
  split
  · rename_i hr
    have hh : 64 * (Q : ℝ) ≤ (total n σ : ℝ) / b := by
      rw [le_div_iff₀ (by exact_mod_cast NeZero.pos b : (0:ℝ) < b)]
      exact_mod_cast hz
    have hc := Load.accepted_fits hh hr.2 j
    rw [← mul_div_assoc,show (2:ℝ)*total n σ = ↑(2*total n σ) by push_cast; rfl,
      Nat.floor_div_natCast,Nat.floor_natCast] at hc
    exact hc
  exact le_rfl

theorem width (hB : 2 * total n σ / b ≤ S) :
    capacity D b Q P z i r ≤ S := by
  rw [capacity]
  split
  · exact hB
  exact Nat.zero_le _

variable {ξ T η : ℝ}

theorem valid (hd : b < 2^D.digits) (hw : total n σ < 2^w) (hQ : 1 ≤ Q)
    (hz : 64*Q*b ≤ total n σ) (hξ : 0 ≤ ξ) (hg : Bounded (4*total n σ) P ξ T A.G)
    (hr : accepted D b Q P z i r) :
    A.system.Valid (A.batch D hb z i j r) Q P ξ T := by
  have h₀ : b ≤ total n σ := (Nat.le_mul_of_pos_left b (show 0 < 64*Q by omega)).trans hz
  have hh : (A.batch D hb z i j r).count ≤ 2*total n σ/b := by
    simpa only [capacity,ite_eq_left hr] using A.fits D hb z i j r hd hw hz
  refine ⟨h₀,hh,?_,?_⟩
  · rw [A.count D hb z i j r hd hw,ite_eq_left hr]
    exact le_of_not_gt (fun h => hr.2 ⟨j,h⟩)
  refine bounded_roster hg hξ _ (NeZero.pos b) ?_ ?_
  · exact Nat.div_pos (by omega : b ≤ 2*total n σ) (NeZero.pos b)
  exact (Nat.mul_div_le (2*total n σ) b).trans (by omega)

variable [Fintype R] [DecidableEq R]

theorem solves (hd : b < 2^D.digits) (hw : total n σ < 2^w) (hQ : 1 ≤ Q)
    (hz : 64*Q*b ≤ total n σ) (hξ : 0 ≤ ξ) (hg : Bounded (4*total n σ) P ξ T A.G)
    {q : Program (Window.Array S w m g ⊕ R)} (ha : A.Runs q Q P ξ T η)
    (slots : ℕ) (he : slots = capacity D b Q P z i r)
    (hs : (A.batch D hb z i j r).count ≤ slots) (hS : slots ≤ S) :
    Loader.Solves A.order A.src q (A.batch D hb z i j r).e hs hS b
      (oneColor D Q P z i T A.G j r) η := by
  by_cases hr : accepted D b Q P z i r
  · rw [oneColor,ite_eq_left hr]
    rw [capacity,ite_eq_left hr] at he
    subst slots
    exact ha.color _ (A.valid D hb z i j r hd hw hQ hz hξ hg hr) hS
      (actualColors D b Q P z r.1.1) j (A.selected_range D hb z i j r hd hw hr)
  rw [oneColor,ite_eq_right hr]
  rw [capacity,ite_eq_right hr] at he
  subst slots
  exact ha.empty _ hs hS b

end Payload
end CoulombDynamics.Workspace.Borrow
