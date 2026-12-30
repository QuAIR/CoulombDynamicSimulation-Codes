module

public import CoulombDynamics.Uniform.Stream.FieldWords
public import CoulombDynamics.Uniform.MachineCost

/-!
# Register kernels for one quadratic tower level

The base is one bit. At each higher level the scale is the size of
the lower field. Repeated squaring computes this scale using the
height parameter, without iterating over the field. Repeated doubling
is used for individual coordinate masks.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field

open Machine

inductive Reg
  | a | b | c | d | e | q
  deriving DecidableEq, Fintype

abbrev Formula := Expr Reg
abbrev State := Reg → ℕ

def bank (a b c d e q : ℕ) : State
  | .a => a
  | .b => b
  | .c => c
  | .d => d
  | .e => e
  | .q => q

def two (a b : ℕ) := bank a b 0 0 0 0

def exec (F : Reg → Formula) (B : ℕ) := tick F (Machine.width F B)

def double : Unit → Expr Unit := fun _ => .binary .add (.get ()) (.get ())
def square : Unit → Expr Unit := fun _ => .binary .mul (.get ()) (.get ())

def basisMask (B i : ℕ) :=
  ((tick double (Machine.width double B))^[i] (fun _ => 1)) ()

def scale (B n : ℕ) :=
  ((tick square (Machine.width square B))^[n] (fun _ => 2)) ()

def binary : Reg → Formula
  | .a => .binary .mul (.get .a) (.get .b)
  | i => .get i

def extract : Reg → Formula
  | .a => .binary .mod (.binary .div (.get .a) (.get .b)) (.lit 2)
  | i => .get i

/-- Split packed arguments into the four input halves and extract the anchor. -/
def parts : Reg → Formula
  | .a => .binary .mod (.get .a) (.get .q)
  | .b => .binary .div (.get .a) (.get .q)
  | .c => .binary .mod (.get .b) (.get .q)
  | .d => .binary .div (.get .b) (.get .q)
  | .e => .binary .div (.get .q) (.lit 2)
  | .q => .get .q

/-- Combine the four subproducts and the product with the anchor. -/
def join : Reg → Formula
  | .a => .binary .add (.binary .xor (.get .a) (.get .b))
      (.binary .mul (.get .q) (.binary .xor (.binary .xor (.get .c) (.get .d)) (.get .e)))
  | i => .get i

variable {B n a b c d e q i : ℕ}

theorem basisMask_eq (h : i ≤ B) : basisMask B i = 2^i := by
  suffices he : ((tick double (Machine.width double B))^[i] (fun _ => 1)) =
      fun _ => 2^i from congrFun he ()
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply',ih (by omega),tick_eq _
      (fun _ => Nat.pow_le_pow_right (by decide) (by omega : i ≤ B))]
    funext j
    change 2^i + 2^i = _
    rw [pow_succ,Nat.mul_two]

theorem scale_eq (h : 2^n ≤ B) : scale B n = 2^(2^n) := by
  suffices he : ((tick square (Machine.width square B))^[n] (fun _ => 2)) =
      fun _ => 2^(2^n) from congrFun he ()
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ] at h
    have hn : 2^n ≤ B := by omega
    rw [Function.iterate_succ_apply',ih hn,tick_eq _
      (fun _ => Nat.pow_le_pow_right (by decide) hn)]
    funext j
    change 2^(2^n) * 2^(2^n) = _
    rw [pow_succ 2 n,Nat.mul_two,pow_add]

theorem two_eq (F : Reg → Formula) (ha : a ≤ 2^B) (hb : b ≤ 2^B) :
    exec F B (two a b) = step F (two a b) := by
  rw [exec,tick_eq _ (by intro i; cases i <;> first | assumption | exact Nat.zero_le _)]

theorem binary_eq (ha : a ≤ 2^B) (hb : b ≤ 2^B) :
    exec binary B (two a b) .a = a*b := by rw [two_eq _ ha hb]; rfl

theorem extract_eq (ha : a ≤ 2^B) (hb : b ≤ 2^B) :
    exec extract B (two a b) .a = a/b%2 := by rw [two_eq _ ha hb]; rfl

theorem parts_eq (ha : a ≤ 2^B) (hb : b ≤ 2^B) (hq : q ≤ 2^B) :
    exec parts B (bank a b 0 0 0 q) = bank (a%q) (a/q) (b%q) (b/q) (q/2) q := by
  rw [exec,tick_eq _ (by intro i; cases i <;> first | assumption | exact Nat.zero_le _)]
  funext i
  cases i <;> rfl

theorem join_eq (ha : a ≤ 2^B) (hb : b ≤ 2^B) (hc : c ≤ 2^B)
    (hd : d ≤ 2^B) (he : e ≤ 2^B) (hq : q ≤ 2^B) :
    exec join B (bank a b c d e q) .a = (a ^^^ b) + q*((c ^^^ d) ^^^ e) := by
  rw [exec,tick_eq _ (by intro i; cases i <;> assumption)]
  rfl

end CoulombDynamics.Uniform.Field
