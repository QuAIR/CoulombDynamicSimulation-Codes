module

public import CoulombDynamics.Partition.TableBits
public import CoulombDynamics.Partition.PolynomialSeed
public import CoulombDynamics.Workspace.Multiply

/-!
# Gate-generating networks for the polynomial seed

Each multiplication outputs the XOR of the pairwise bit products selected
by the cubic structure table. Horner evaluation uses each intermediate
word once, so composing the networks does not duplicate the recursion.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Seed

open Execution Workspace Workspace.Network

variable {I : Type} [Fintype I] [DecidableEq I] {d k : ℕ}

/-- Reduce a finite bit vector by exclusive OR. -/
def xorList : {n : ℕ} → (Fin n → Network I Unit) → Network I Unit
  | 0, _ => fixed I 0
  | _ + 1, f => (f 0).plus (xorList (fun i => f i.succ))

theorem run_xorList (f : Fin d → Network I Unit) (x : Bits I) :
    (xorList f).run x () = ∑ i, (f i).run x () := by
  induction d with
  | zero => simp [xorList]
  | succ d ih => rw [xorList, run_plus, ih, Fin.sum_univ_succ]

theorem size_xorList (f : Fin d → Network I Unit) {B : ℕ} (h : ∀ i, (f i).size ≤ B) :
    (xorList f).size ≤ 1 + d * (B + 4) := by
  induction d with
  | zero => simp [xorList]
  | succ d ih =>
    specialize ih (fun i => f i.succ) (fun _ => h _)
    rw [xorList, size_plus, Nat.succ_mul]
    have := h 0
    omega

namespace BinaryField

variable (D : BinaryField)

/-- Bitwise XOR of two encoded elements. -/
def fieldAdd : Network (Pair D.digits) (Fin D.digits) :=
  bundle (fun i => (bit (.inl i)).plus (bit (.inr i)))

theorem run_fieldAdd (x y : D.carrier) :
    D.fieldAdd.run (Sum.elim (D.bits x) (D.bits y)) = D.bits (x + y) := by
  funext i
  simp [fieldAdd]

theorem size_fieldAdd : D.fieldAdd.size ≤ D.digits * (6 + D.digits + 1) :=
  size_bundle _ (fun _ => by simp)

/-- Products use the binary field structure table, with no variable address lookup. -/
def fieldMul : Network (Pair D.digits) (Fin D.digits) :=
  bundle fun m => xorList fun i => xorList fun j =>
    ((bit (.inl i)).times (bit (.inr j))).times (fixed _ (D.entry i j m))

theorem run_fieldMul (x y : D.carrier) :
    D.fieldMul.run (Sum.elim (D.bits x) (D.bits y)) = D.bits (x * y) := by
  funext m
  rw [bits_mul]
  simp only [fieldMul, run_bundle, run_xorList, run_times, run_bit, run_fixed,
    Sum.elim_inl, Sum.elim_inr]

theorem size_fieldMul :
    D.fieldMul.size ≤ D.digits * (1 + D.digits * (1 + D.digits * (17 + 4) + 4) +
      D.digits + 1) := by
  refine size_bundle _ fun _ => size_xorList _ fun _ => size_xorList _ fun _ => ?_
  simp

/-- Shared input positions for a point and the coefficient words. -/
def horner (z : Fin D.digits → I) :
    {k : ℕ} → (Fin k → Fin D.digits → I) → Network I (Fin D.digits)
  | 0, _ => constant I 0
  | _ + 1, a =>
    let tail := horner z (fun i => a i.succ)
    let shifted := ((route z).fork tail).thenNet D.fieldMul
    ((route (a 0)).fork shifted).thenNet D.fieldAdd

theorem evaluate_succ (a : Fin (k + 1) → D.carrier) (x : D.carrier) :
    evaluate a x = a 0 + x * evaluate (fun i : Fin k => a i.succ) x := by
  rw [evaluate, Fin.sum_univ_succ, evaluate, Finset.mul_sum, Fin.val_zero, pow_zero, mul_one]
  exact congrArg (a 0 + ·) (Finset.sum_congr rfl fun i _ => by rw [Fin.val_succ, pow_succ]; ring)

theorem run_horner (z : Fin D.digits → I) (a : Fin k → Fin D.digits → I)
    (x : Bits I) (p : D.carrier) (c : Fin k → D.carrier)
    (hz : x ∘ z = D.bits p) (ha : ∀ i, x ∘ a i = D.bits (c i)) :
    (D.horner z a).run x = D.bits (evaluate c p) := by
  induction k with
  | zero => simp [horner, evaluate]
  | succ k ih =>
    rw [horner, run_thenNet, run_fork, run_route, ha, run_thenNet, run_fork, run_route, hz,
      ih _ (fun i => c i.succ) (fun i => ha i.succ), run_fieldMul, run_fieldAdd, evaluate_succ]

def siteCost (d k : ℕ) := d + k *
  (6 * d + d * (6 + d + 1) + d * (1 + d * (1 + d * (17 + 4) + 4) + d + 1))

theorem size_horner (z : Fin D.digits → I) (a : Fin k → Fin D.digits → I) :
    (D.horner z a).size ≤ siteCost D.digits k := by
  induction k with
  | zero => simp [horner, siteCost]
  | succ k ih =>
    specialize ih (fun i => a i.succ)
    simp only [horner, size_thenNet, size_fork, size_route, Fintype.card_sum, Fintype.card_fin]
    unfold siteCost at *
    rw [Nat.succ_mul]
    have := D.size_fieldMul
    have := D.size_fieldAdd
    omega

end BinaryField

end CoulombDynamics.Partition.Seed
