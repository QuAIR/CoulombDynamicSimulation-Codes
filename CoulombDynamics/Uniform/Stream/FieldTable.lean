module

public import CoulombDynamics.Uniform.Stream.FieldResources
public import CoulombDynamics.Partition.SeedWidth

/-!
# From generated masks to the actual seed-evaluation networks

The generator obtains every mask from a tape built out of the height
and coordinate indices alone. The resulting networks agree as networks,
including their gate lists and all workspace, with the field multiplier
and Horner evaluator used by the color circuits.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field

open Execution Workspace Partition.Seed Partition.Seed.BinaryField

def bitAt (n B i j m : ℕ) : Fin 2 :=
  Fin.ofNat 2 (((Tape.generate n i j m).foldl (Tape.runOne B) []).headD 0)

def table (n B : ℕ) (i j m : Fin B) := bitAt n B i.val j.val m.val

theorem table_eq (n : ℕ) : table n (tower n).digits = (tower n).entry := by
  funext i j m
  unfold table bitAt
  rw [Tape.generate_eq,Tape.execute_entry le_rfl]
  exact Fin.ext (Nat.mod_eq_of_lt (Fin.isLt _))

noncomputable section

open Workspace.Network

def multiplier (n B : ℕ) : Network (Pair B) (Fin B) :=
  bundle fun m => xorList fun i => xorList fun j =>
    ((bit (.inl i)).times (bit (.inr j))).times (fixed _ (table n B i j m))

theorem multiplier_eq (n : ℕ) :
    multiplier n (tower n).digits = (tower n).fieldMul := by
  rw [multiplier,table_eq]
  rfl

variable {I : Type} [Fintype I] [DecidableEq I] {k : ℕ}

def evaluator (n : ℕ) (z : Fin (tower n).digits → I) :
    {k : ℕ} → (Fin k → Fin (tower n).digits → I) → Network I (Fin (tower n).digits)
  | 0, _ => constant I 0
  | _+1, a =>
    let tail := evaluator n z (fun i => a i.succ)
    let shifted := ((route z).fork tail).thenNet (multiplier n (tower n).digits)
    ((route (a 0)).fork shifted).thenNet (tower n).fieldAdd

theorem evaluator_eq (n : ℕ) (z : Fin (tower n).digits → I)
    (a : Fin k → Fin (tower n).digits → I) :
    evaluator n z a = (tower n).horner z a := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [evaluator,horner,ih,multiplier_eq]

theorem chosen_multiplier (R : ℕ) :
    multiplier (height R) (chosen R).digits = (chosen R).fieldMul :=
  multiplier_eq (height R)

theorem table_resources (n : ℕ) :
    let B := (tower n).digits
    (∑ i : Fin B, ∑ j : Fin B, ∑ m : Fin B,
      Tape.entryTime n i.val j.val m.val) ≤ Tape.tableTime B ∧
    ∀ i j m : Fin B, ∀ k,
      let t := Tape.generate n i.val j.val m.val
      let s := (t.take k).foldl (Tape.runOne B) []
      Machine.Fits (Tape.slotBits B) s ∧
        B^3 + 3*(B+1) +
          (t.length * (4+3*(B+1)) + (s.length+12) * Tape.slotBits B + Tape.scratch B)
        ≤ Tape.tableSpace B := by
  have h : 2^n ≤ (tower n).digits := (tower_digits n).symm.le
  refine ⟨Tape.table_time h,fun i j m k => ?_⟩
  have hs := Tape.run_space h i.isLt.le j.isLt.le m.isLt.le k
  exact ⟨hs.1,Nat.add_le_add_left hs.2 _⟩

theorem polynomial :
    ∃ C d : ℕ, ∀ B, Tape.tableTime B + Tape.tableSpace B ≤ C*(B+1)^d :=
  (Tape.tableTime + Tape.tableSpace).polynomial

end
end CoulombDynamics.Uniform.Field
