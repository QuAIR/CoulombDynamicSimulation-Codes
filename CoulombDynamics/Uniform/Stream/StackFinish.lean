module

public import CoulombDynamics.Uniform.Stream.StackRun

/-!
# Signed quotients and modular turns using unsigned instructions

The negative quotient is obtained by shifting the magnitude down
by one before division, then increasing the quotient by one. The
last reduction subtracts the negative residue modulo the period.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Rotation.Interpreter.Bank

open Machine

def quotient : Reg → Expr Reg
  | .pos => .binary .div (.binary .mul (.get .pos) (.get .auxPos)) (.get .den)
  | .neg => .select (.get .neg)
      (.binary .add (.binary .div
        (.binary .sub (.binary .mul (.get .neg) (.get .auxPos)) (.lit 1))
        (.get .den)) (.lit 1)) (.lit 0)
  | _ => .lit 0

theorem signed_div (z : ℤ) (k d : ℕ) (hk : 0 < k) (hd : 0 < d) :
    ((z.toNat*k/d:ℕ):ℤ) -
      ((if (-z).toNat = 0 then 0 else ((-z).toNat*k-1)/d + 1:ℕ):ℤ) =
      z*(k:ℤ)/(d:ℤ) := by
  by_cases hz : 0 ≤ z
  · have hu : (-z).toNat = 0 := by omega
    simp [hu,Int.natCast_ediv,Int.toNat_of_nonneg hz]
  have hn : 0 < (-z).toNat := by omega
  have he : z*(k:ℤ) = Int.negSucc ((-z).toNat*k-1) := by
    rw [Int.negSucc_eq,Int.ofNat_sub (Nat.mul_pos hn hk),Nat.cast_mul,
        Int.toNat_of_nonneg (by omega : 0 ≤ -z)]
    ring
  rw [he,Int.negSucc_ediv _ (by omega : 0 < (d:ℤ))]
  simp [show z.toNat = 0 by omega,hn.ne',Int.natCast_ediv]
  rfl

def divide (w k : ℕ) (x : Fraction) : ℤ :=
  let v := tick quotient (Machine.width quotient w)
    (input x (.literal ((2^k:ℕ):ℤ)))
  (v .pos:ℤ) - (v .neg:ℤ)

theorem divide_eq {w k : ℕ} {x : Fraction} (h : x.Fits w) (hk : k ≤ w) :
    divide w k x = x.num * 2^k / x.den := by
  have ht := Fraction.fits_literal ((2^k:ℕ):ℤ) (b:=w)
    (by rw [Int.natAbs_natCast]; exact Nat.pow_le_pow_right (by decide) hk)
  rw [divide,tick_eq quotient (bounded h ht)]
  simp only [step,quotient,Expr.eval,Op.eval,input,
    Fraction.literal,Int.toNat_natCast]
  refine (signed_div x.num _ _ (Nat.two_pow_pos k) h.1).trans ?_
  simp

def readFixed (w k : ℕ) (f : Formula) := divide w k (evaluate w f)

theorem readFixed_eq {w k : ℕ} {f : Formula} (h : f.cost+k ≤ w) :
    readFixed w k f = fixed f k := by
  rw [readFixed,evaluate_eq (by omega : f.cost ≤ w),execute_eq,
    divide_eq (f.fits.mono (by omega : f.cost ≤ w)) (by omega),fixed_eq]
  rfl

def feeFixed : ℕ := commands + factor quotient + 2

theorem costs_fixed {f : Formula} {k w : ℕ} (h : f.cost+k ≤ w) :
    (f.emit.map charge).sum + instructions quotient 1 ≤ (w+1)*feeFixed ∧
    Machine.storage quotient w ≤ feeFixed*(w+1) := by
  obtain ⟨ht,hs⟩ := costs quotient 1 w
  rw [mul_one] at ht
  have h₀ := (total f.emit).trans (Nat.mul_le_mul_right _ (f.length_emit.trans
    (show f.cost ≤ w by omega)))
  unfold feeFixed
  exact ⟨by nlinarith,hs.trans (Nat.mul_le_mul_right _ (by omega))⟩

end CoulombDynamics.Uniform.Rotation.Interpreter.Bank
