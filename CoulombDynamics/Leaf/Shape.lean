module

public import CoulombDynamics.Leaf.Branch
public import CoulombDynamics.Leaf.TapeSize

/-!
# Register sizes for all three physical cases

The bounds are logarithmic in the global record count and
momentum cutoff. No lower bound on the width of a selected
window is needed.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator

open CoulombDynamics.Model CoulombDynamics.Frame
open scoped Classical


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Leaf.Formula
open CoulombDynamics.Partition CoulombDynamics.Leaf.Rates
set_option synthInstance.maxSize 2048

variable {n m g q b w d s : ℕ} {z : FinalTime.Stage} {p : Parameters} {T : ℝ}
  {r : ScalarSample p T b}


namespace Branch
variable {H : ℕ}

structure Shape (r : ScalarSample p T b) (n m q w d s H : ℕ) : Prop where
  cutoff : m ≤ 2^H
  records : r.records n ≤ 2^H
  order : 1 ≤ q
  degree : q ≤ H
  samples : b ≤ H
  roster : w ≤ 2^H
  clock : d ≤ H
  ticket : s ≤ H

def span (H : ℕ) := 16+5*H

def precision (H : ℕ) := 8+4*span H

namespace Shape
variable (h : Shape r n m q w d s H)
include h

theorem particles : n ≤ 2^H := by
  have hv := h.records
  rw [ScalarSample.records,recordCount_eq] at hv
  omega

theorem bands : bandsNeeded n m ≤ 8+3*H :=
  bandsNeeded_budget (by exact_mod_cast h.particles) (by exact_mod_cast h.cutoff)

theorem address : Nat.clog 2 (w+1) ≤ span H := by
  have hw := h.roster
  have hu : Nat.clog 2 (w+1) ≤ H+1 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_succ]
    have hz : 0 < (2:ℕ)^H := by positivity
    omega
  unfold span; omega

theorem field : Nat.clog 2 (2*m+1) ≤ span H := by
  have hm := h.cutoff
  have hu : Nat.clog 2 (2*m+1) ≤ H+2 := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    have hz : 0 < (2:ℕ)^H := by positivity
    omega
  unfold span; omega

theorem tape : Tape.Bounds m (bandsNeeded n m) q (span H) := by
  have hb := h.degree
  have hj := h.bands
  have ht := Tape.transfer_le (L:=H) (m:=m) (by exact_mod_cast h.cutoff)
  unfold Tape.transferSize at ht
  unfold span
  exact ⟨(Tape.ceilLog_le _).trans (by omega),(Tape.ceilLog_le _).trans (by omega),
    (Tape.ceilLog_le _).trans (by omega),by omega,by omega⟩

theorem grid : Walk.FitsGrid m (span H) := by
  have ht := h.tape
  have hh := shellCount_budget (m:=m) (L:=H) (by exact_mod_cast h.cutoff)
  exact ⟨h.cutoff.trans (Nat.pow_le_pow_right (by decide) (by unfold span; omega)),
    hh.trans (by unfold span; omega),Nat.pow_le_pow_right (by decide) ht.shell,
    Nat.pow_le_pow_right (by decide) ht.slot⟩

theorem timer : q ≤ 2^precision H := by
  apply h.degree.trans
  apply (Nat.le_of_lt Nat.lt_two_pow_self).trans
  exact Nat.pow_le_pow_right (by decide) (by unfold precision span; omega)

theorem limit : Walk.limit m q ≤ 2^precision H := by
  have hg := h.grid
  have hc : Fintype.card (Position q) ≤ 4*2^span H := by
    rw [Walk.position_card]
    exact (Walk.codeCount_le q).trans (Nat.mul_le_mul_left _
      ((show q+1 ≤ 2^q from Nat.lt_two_pow_self).trans
        (Nat.pow_le_pow_right (by decide) (by have := h.degree; unfold span; omega))))
  have hv : 2^span H ≤ (2^span H:ℕ)^4 :=
    Nat.le_self_pow (by decide) _
  have hu : Fintype.card (Position q)*3*m^2 ≤ 12*(2^span H)^4 := by
    calc
      _ ≤ 4*(2^span H)*3*(2^span H)^2 := Nat.mul_le_mul
        (Nat.mul_le_mul_right _ hc) (Nat.pow_le_pow_left hg.cutoff _)
      _ = 12*(2^span H)^3 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by positivity) (by decide))
  rw [Walk.limit,precision,add_comm 8,mul_comm 4,pow_add,pow_mul]
  have := hg.cutoff
  have := hg.width
  have := hg.capacity
  omega

end Shape

end Branch
end CoulombDynamics.Leaf
