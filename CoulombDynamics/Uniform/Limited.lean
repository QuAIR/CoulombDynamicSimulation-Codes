module

public import CoulombDynamics.Uniform.Machine

/-!
# Bounding every register operation, including intermediates
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Machine

open Execution

variable {R : Type}

variable {x y u v : ℕ}

theorem Op.range (op : Op) (hx : x < 2^u) (hy : y < 2^v) :
    op.eval x y < 2^(u+v+1) := by
  have hx' : x < 2^(u+v) := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hy' : y < 2^(u+v) := hy.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hp : 2^(u+v) < 2^(u+v+1) := Nat.pow_lt_pow_right (by decide) (by omega)
  cases op <;> simp only [Op.eval]
  · rw [pow_succ]; omega
  · omega
  · apply lt_trans _ hp
    rw [pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  · exact (Nat.div_le_self ..).trans_lt (hx'.trans hp)
  · exact (Nat.mod_le ..).trans_lt (hx'.trans hp)
  · split <;> omega
  · split <;> omega
  · exact (Nat.xor_lt_two_pow hx' hy').trans hp
  · exact Nat.and_le_left.trans_lt (hx'.trans hp)
  · exact (Nat.or_lt_two_pow hx' hy').trans hp

/-- Finite registers are truncated after every operation, including both
arguments of a comparison. The overflow proof includes unused alternatives. -/
def Expr.limited (x : R → ℕ) (B : ℕ) : Expr R → ℕ
  | .get i => x i % 2^B
  | .lit n => n % 2^B
  | .binary op p q => op.eval (p.limited x B) (q.limited x B) % 2^B
  | .select t p q =>
    if t.limited x B = 0 then q.limited x B else p.limited x B

theorem Expr.limited_lt (e : Expr R) (s : R → ℕ) (B : ℕ) :
    e.limited s B < 2^B := by
  induction e with
  | select t p q _ hp hq => rw [limited]; split <;> assumption
  | _ => rw [limited]; exact Nat.mod_lt _ (by positivity)

variable {s : R → ℕ} {w B : ℕ}

theorem Expr.eval_lt (e : Expr R) (hs : ∀ i, s i ≤ 2^w) :
    e.eval s < 2^((w+1)*e.size) := by
  induction e with
  | get i =>
    rw [eval,size,Nat.mul_one]
    exact (hs i).trans_lt (Nat.pow_lt_pow_right (by decide) (by omega))
  | lit n =>
    rw [eval,size]
    exact (Nat.le_pow_clog (b:=2) (by decide) (n+1)).trans
      (Nat.pow_le_pow_right (by decide) ((Nat.le_succ _).trans
        (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))))
  | binary op p q hp hq =>
    rw [eval,size]
    apply (op.range hp hq).trans_le
    apply Nat.pow_le_pow_right (by decide)
    simp only [Nat.mul_add,Nat.mul_one]
    omega
  | select t p q _ hp hq =>
    rw [eval,size]
    split
    · exact hq.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))
    · exact hp.trans_le (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))

theorem Expr.limited_eq (e : Expr R) (hs : ∀ i, s i ≤ 2^w)
    (hB : (w+1)*e.size ≤ B) : e.limited s B = e.eval s := by
  induction e with
  | get i =>
    exact Nat.mod_eq_of_lt (((get i).eval_lt hs).trans_le (Nat.pow_le_pow_right (by decide) hB))
  | lit n =>
    exact Nat.mod_eq_of_lt (((lit n).eval_lt hs).trans_le (Nat.pow_le_pow_right (by decide) hB))
  | binary op p q hp hq =>
    have hh := ((binary op p q).eval_lt hs).trans_le (Nat.pow_le_pow_right (by decide) hB)
    simp only [size,Nat.mul_add,Nat.mul_one] at hB
    rw [limited,hp (by omega),hq (by omega)]
    exact Nat.mod_eq_of_lt hh
  | select t p q ht hp hq =>
    simp only [size,Nat.mul_add,Nat.mul_one] at hB
    rw [limited,ht (by omega),hp (by omega),hq (by omega)]
    rfl
