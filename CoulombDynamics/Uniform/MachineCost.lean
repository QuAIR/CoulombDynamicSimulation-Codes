module

public import CoulombDynamics.Uniform.Stack

/-!
# Time and bit storage of compiled register loops
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Machine

open Execution

variable {R : Type}

variable [Fintype R]

/-- A fixed controller reads one register bank and writes the other.
It runs a separate stack program for each output, then swaps banks. -/
def tick (F : R → Expr R) (B : ℕ) (x : R → ℕ) : R → ℕ :=
  fun i => (stack x B [] (F i).emit).headD 0

def size (F : R → Expr R) : ℕ := ∑ i, (F i).size

def width (F : R → Expr R) (w : ℕ) : ℕ := (w+1) * (size F + 1)

def instructions (F : R → Expr R) (fuel : ℕ) : ℕ :=
  fuel * ((∑ i, ((F i).emit.length+1)) + 1)

def storage (F : R → Expr R) (w : ℕ) : ℕ :=
  (2*Fintype.card R + size F) * width F w

theorem le_size (F : R → Expr R) (i : R) : (F i).size ≤ size F :=
  Finset.single_le_sum (f:=fun i => (F i).size) (by intros; omega) (Finset.mem_univ i)

theorem tick_eq (F : R → Expr R) {x : R → ℕ} {w : ℕ} (h : ∀ i, x i ≤ 2^w) :
    tick F (width F w) x = step F x := by
  funext i
  rw [tick,Expr.execute,Expr.limited_eq (B:=width F w) _ h (Nat.mul_le_mul_left _ ((le_size F i).trans
    (Nat.le_succ _)))]
  rfl

variable {F : R → Expr R} {x : R → ℕ} {fuel w : ℕ}

theorem Bounded.execute (h : Bounded F x fuel w) {k : ℕ} (hk : k ≤ fuel) :
    (tick F (width F w))^[k] x = (step F)^[k] x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply',ih (by omega)]
    exact tick_eq F (h k (by omega))

theorem Bounded.registers (h : Bounded F x fuel w) {k : ℕ} (hk : k ≤ fuel) (i : R) :
    ((tick F (width F w))^[k] x) i < 2^width F w := by
  rw [h.execute hk]
  have hw : w < width F w := (Nat.lt_succ_self _).trans_le
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  exact (h _ hk i).trans_lt (Nat.pow_lt_pow_right (by decide) hw)

theorem peak (F : R → Expr R) (w : ℕ) (x : R → ℕ) (i : R) (j : ℕ) :
    let s := stack x (width F w) [] ((F i).emit.take j)
    Fits (width F w) s ∧ (2*Fintype.card R+s.length) * width F w ≤ storage F w := by
  have hp := (F i).peak x (width F w) j
  exact ⟨hp.1,Nat.mul_le_mul_right _ (Nat.add_le_add_left (hp.2.trans (le_size F i)) _)⟩

/-- All constants are fixed by the program before receiving any data. -/
def factor (F : R → Expr R) : ℕ :=
  (2*Fintype.card R+size F+1)*(size F+1)

theorem costs (F : R → Expr R) (fuel w : ℕ) :
    instructions F fuel ≤ factor F * fuel ∧ storage F w ≤ factor F * (w+1) := by
  constructor
  · rw [instructions,Nat.mul_comm fuel,Finset.sum_add_distrib,
      Finset.sum_const,Finset.card_univ,smul_eq_mul,Nat.mul_one]
    have h : ∑ i, (F i).emit.length ≤ size F :=
      Finset.sum_le_sum fun _ _ => Expr.emit_length _
    exact Nat.mul_le_mul_right fuel (le_trans (by omega)
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos (size F))))
  · rw [storage,width,factor,← Nat.mul_assoc, Nat.mul_right_comm]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.le_succ _))

end CoulombDynamics.Uniform.Machine
