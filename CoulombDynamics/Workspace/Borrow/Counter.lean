module

public import CoulombDynamics.Workspace.Borrow.Listing

/-!
# Read-only counter scans

The recursion is a tail call with a cursor and an accumulator. At every
cursor the accumulator is bounded by the total of all entries. This
will be applied only to streams of total mass at most the record count.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Borrow.Listing

open Finset

variable {n : ℕ} (f : Fin n → ℕ)

def scan : (r : ℕ) → r ≤ n → ℕ → ℕ
  | 0,_,a => a
  | r+1,h,a => scan r (by omega) (a+f ⟨r,h⟩)

def remaining (r : ℕ) := ∑ i : Fin n with i.val < r, f i

theorem remaining_step (r : ℕ) (h : r+1 ≤ n) :
    remaining f (r+1) = f ⟨r,h⟩ + remaining f r := by
  have he : (univ.filter fun i : Fin n => i.val < r+1) =
      insert ⟨r,h⟩ (univ.filter fun i => i.val < r) := by
    ext i
    simp [Fin.ext_iff]
    omega
  rw [remaining,remaining,he,sum_insert (by simp)]

theorem scan_eq (r : ℕ) (h : r ≤ n) (a : ℕ) :
    scan f r h a = a+remaining f r := by
  induction r generalizing a with
  | zero => simp [scan,remaining]
  | succ r ih => rw [scan,ih,Nat.add_assoc,remaining_step f r h]

def tally := scan f n le_rfl 0

theorem tally_eq : tally f = ∑ i, f i := by
  rw [tally,scan_eq,remaining]
  simp

theorem bounded_cursor {N r a : ℕ} (hr : r+1 ≤ n) (ha : a+remaining f (r+1) ≤ N) :
    a ≤ N ∧ a + f ⟨r,hr⟩ ≤ N ∧ (a+f ⟨r,hr⟩) + remaining f r ≤ N := by
  rw [remaining_step _ _ hr] at ha
  omega

theorem bounded_start {N : ℕ} (h : tally f ≤ N) : 0 + remaining f n ≤ N := by
  rwa [tally,scan_eq] at h

end CoulombDynamics.Workspace.Borrow.Listing
