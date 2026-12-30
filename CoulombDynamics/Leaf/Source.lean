module

public import CoulombDynamics.Partition.Window
public import CoulombDynamics.Uniform.Words

/-!
# Source metadata on the packed window

A replicated charge has an unsigned dyadic numerator and its denominator
contains the exact copy count. The zero source is a valid position with
zero charge and denominator one.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section
namespace CoulombDynamics.Leaf

open Matrix
open scoped Matrix.Norms.L2Operator


open CoulombDynamics.Execution CoulombDynamics.Workspace CoulombDynamics.Partition
open CoulombDynamics.Model CoulombDynamics.Frame CoulombDynamics.Uniform

namespace Source

variable {p : Parameters} {T : ℝ} {b n t w : ℕ} (r : ScalarSample p T b)

def numerator : r.Replica → ℕ
  | none => 0
  | some ⟨i,_⟩ => ((r.charge i).code - 1).toNat

def denominator : r.Replica → ℕ
  | none => 1
  | some ⟨i,_⟩ => 2^b * r.coarse.copies i

def coordinate : r.Replica → Fin 3 → ℤ
  | none => 0
  | some ⟨i,_⟩ => fun k => (r.position i k).code

theorem denominator_pos (x : r.Replica) : 0 < denominator r x := by
  rcases x with _ | ⟨i,j⟩
  · exact Nat.zero_lt_one
  · exact Nat.mul_pos (by positivity) (r.coarse.copies_pos i)

theorem value_eq (x : r.Replica) :
    (numerator r x : ℝ) / denominator r x = r.table.value x := by
  rcases x with _ | ⟨i,j⟩
  · simp [numerator, ScalarSample.table, CoarseCharges.table]
  · change ((Int.toNat ((r.charge i).code - 1) : ℕ) : ℝ) / ↑(2^b * r.coarse.copies i : ℕ) =
      (r.charge i).down / r.coarse.copies i
    have he : ((Int.toNat ((r.charge i).code-1) : ℕ) : ℤ) =
        max 0 ((r.charge i).code-1) := by omega
    rw [DyadicSample.down_code, gridValue, ← he, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_ofNat, div_div]

theorem coordinate_eq (x : r.Replica) (k : Fin 3) :
    gridValue b (coordinate r x k) = r.table.position x k := by
  rcases x with _ | ⟨i,j⟩
  · simp [coordinate, gridValue, ScalarSample.table, CoarseCharges.table]
  · rfl

theorem numerator_le (x : r.Replica) : numerator r x ≤ denominator r x := by
  have h := r.table.le_one x
  rw [← value_eq, div_le_one (Nat.cast_pos.mpr (denominator_pos r x))] at h
  exact_mod_cast h

theorem denominator_bound (hr : r.records n ≤ 2^t) (x : r.Replica) :
    denominator r x ≤ 2^(b+t) := by
  rcases x with _ | ⟨i,j⟩
  · exact Nat.one_le_pow _ _ (by decide)
  · rw [ScalarSample.records, recordCount_eq, Fintype.card_option, Fintype.card_sigma] at hr
    have h := Finset.single_le_sum (f := r.coarse.copies)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    simp only [Fintype.card_fin] at hr
    rw [denominator, pow_add]
    exact Nat.mul_le_mul_left _ (by omega)

theorem coordinate_bound (x : r.Replica) (k : Fin 3) :
    (coordinate r x k).natAbs ≤ 2^(1+b) := by
  rcases x with _ | ⟨i,j⟩
  · simp [coordinate]
  · exact sample_code_bound (w:=0) _ (by
      rw [abs_of_nonneg (Int.fract_nonneg _), pow_zero]
      exact (Int.fract_lt_one _).le)

def src (w : ℕ) (x : r.Replica) : Bits (Window.Position w) :=
  Sum.elim (fun _ => 1) (Sum.elim (fun _ => 1) (Sum.elim 0
    (Sum.elim (digits w (numerator r x)) (Sum.elim (digits w (denominator r x))
      (fun j => signedDigits w (coordinate r x j.1) j.2)))))

def readNum (x : Bits (Window.Position w)) : Workspace.Word w :=
  fun i => x (.inr (.inr (.inr (.inl i))))

def readDen (x : Bits (Window.Position w)) : Workspace.Word w :=
  fun i => x (.inr (.inr (.inr (.inr (.inl i)))))

def readCoord (x : Bits (Window.Position w)) (k : Fin 3) : Bits (Workspace.Signed w) :=
  fun i => x (.inr (.inr (.inr (.inr (.inr (k,i))))))

theorem exact_num (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ w) (x : r.Replica) :
    value (readNum (src r w x)) = numerator r x := by
  change value (digits w (numerator r x)) = _
  rw [value_digits]
  exact Nat.mod_eq_of_lt (((numerator_le r x).trans (denominator_bound r hr x)).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem exact_den (hr : r.records n ≤ 2^t) (hw : b+t+2 ≤ w) (x : r.Replica) :
    value (readDen (src r w x)) = denominator r x := by
  change value (digits w (denominator r x)) = _
  rw [value_digits]
  exact Nat.mod_eq_of_lt ((denominator_bound r hr x).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega)))

theorem exact_coord (hw : b+2 ≤ w) (x : r.Replica) (k : Fin 3) :
    signedValue (readCoord (src r w x) k) = coordinate r x k :=
  signedValue_signedDigits ((coordinate_bound r x k).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega)))

end Source
end CoulombDynamics.Leaf
