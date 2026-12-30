module

public import CoulombDynamics.Uniform.Stream.PacedGates
public import CoulombDynamics.Workspace.Borrow.DirectoryCosts

/-!
# Serving input preparation and restoration with actual gate slots
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Preparation

open Execution Model Rotation Workspace.Borrow.Listing.InPlace

/- Each end contains a fixed number of zero-angle gates per electron.
The directory pass can change classical input rows during these slots.
The occupied quantum wires are exactly those of the core program. -/

open Matrix

variable {W β : Type} {n k b C L : ℕ} {p : Parameters}

/-- Encode the loop count directly from the size and the source allowance. -/
def slots (C n : ℕ) := directoryFactor C*n

theorem setup_slots (e : FinalTime.Pairing n k) (h : p.Admissible n C) :
    probes k (raw e) + (Workspace.Borrow.Lookup.ReadCursor.Overlay.setupTime p.sources +
      Workspace.Borrow.Lookup.ReadCursor.Overlay.resetTime p.sources) ≤ slots C n :=
  directory_setup e h.1

theorem slots_fit (C : ℕ) (hn : (n:ℝ) ≤ 2^L) :
    slots C n < 2^(directoryFactor C+L) := by
  have hx : n ≤ 2^L := by exact_mod_cast hn
  rw [slots,pow_add]
  exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hx)
    (Nat.mul_lt_mul_of_pos_right (Nat.lt_two_pow_self) (by positivity))

def blank (i : W) (b k : ℕ) := List.replicate k (silent i b)

def surround (i : W) (k : ℕ) (t : List (Entry W b)) :=
  blank i b k ++ t ++ blank i b k

/-- A countdown implements the stream of zero-angle gates. -/
def spend (i : W) (consume : β → Entry W b → β) : ℕ → β → β
  | 0,z => z
  | k+1,z => spend i consume k (consume z (silent i b))

theorem spend_eq (i : W) (consume : β → Entry W b → β) (k : ℕ) (z : β) :
    spend i consume k z = (blank i b k).foldl consume z := by
  induction k generalizing z with
  | zero => rfl
  | succ k ih =>
    rw [spend,ih,blank,blank,List.replicate_succ,List.foldl_cons]

theorem serve {t : List (Entry W b)} {f : β → β} (i : W)
    (consume : β → Entry W b → β) (hf : ∀ z, f z = t.foldl consume z)
    (k : ℕ) (z : β) :
    spend i consume k (f (spend i consume k z)) =
      (surround i k t).foldl consume z := by
  rw [surround,List.foldl_append,List.foldl_append,spend_eq,spend_eq,hf]

theorem length (i : W) (k : ℕ) (t : List (Entry W b)) :
    (surround i k t).length = k + t.length + k := by
  simp only [surround,blank,List.length_append,List.length_replicate]

theorem run_length (t : List (Entry W b)) :
    (Rotation.run t).length = t.length := by
  rw [Rotation.run,Code.length_compile,List.length_map]

theorem run_append (t s : List (Entry W b)) :
    Rotation.run (t++s) = Rotation.run t ++ Rotation.run s := by
  rw [Rotation.run,List.map_append,Code.compile_append]
  rfl

variable [Fintype W] [DecidableEq W]

theorem blank_eval (i : W) (b k : ℕ) :
    Program.eval (Rotation.run (blank i b k)) = 1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have he : Rotation.run (blank i b (k+1)) = (read (silent i b)).gate ::
        Rotation.run (blank i b k) := by
      rw [blank,List.replicate_succ]
      rfl
    rw [he,Program.eval_cons,ih,silent_eval,one_mul]

theorem surround_eval (i : W) (k : ℕ) (t : List (Entry W b)) :
    Program.eval (Rotation.run (surround i k t)) = Program.eval (Rotation.run t) := by
  rw [surround,run_append,run_append,Program.eval_append,Program.eval_append,
    blank_eval,one_mul,mul_one]

end CoulombDynamics.Uniform.Preparation
