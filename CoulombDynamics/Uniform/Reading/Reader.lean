module

public import CoulombDynamics.Uniform.Reading.Rescale
public import CoulombDynamics.Uniform.MachineCost

/-!
# A fixed register bank serving queries to the dyadic representative
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Reading.Reader

open Model CoulombDynamics.Frame

open Machine

inductive Register
  | pos | neg | base | requested | side | time | horizon | amount | coord | accuracy
  deriving DecidableEq, Fintype

def address (z : ℤ) (b k : ℕ) : Register → ℕ
  | .pos => z.toNat
  | .neg => (-z).toNat
  | .base => 2^b
  | .requested => 2^k
  | _ => 0

abbrev Term := Machine.Expr Register

def high (a b : Term) : Term := .binary .add a (.binary .sub b a)
def low (a b : Term) : Term := .binary .sub a (.binary .sub a b)

def side : Term := low (high (.get .base) (.get .pos))
  (.binary .mul (.get .base) (.get .requested))

def clock : Term := .binary .sub (.get .pos) (.lit 1)

def position : Term :=
  .binary .mod (.binary .sub (.binary .add (.get .pos) (.get .base))
    (.binary .mod (.get .neg) (.get .base))) (.get .base)

def request (r : Term) : Term :=
  .binary .div (.binary .mul r (.get .requested)) (.get .base)

def program : Register → Term
  | .side => request side
  | .time => request clock
  | .horizon => request (.binary .add clock (.get .base))
  | .amount => request (.binary .add (.get .pos) (.lit 1))
  | .coord => request position
  | .accuracy => request (.lit 1)
  | k => .get k

def read (w b k : ℕ) (z : ℤ) (r : Register) : ℤ :=
  tick program (width program w) (address z b k) r

variable {z : ℤ} {w b k : ℕ}

theorem executed (hz : z.natAbs ≤ 2^w) (hb : b ≤ w) (hk : k ≤ w) (r : Register) :
    read w b k z r = (step program (address z b k) r : ℕ) := by
  have h : ∀ i, address z b k i ≤ 2^w := by
    intro i
    cases i with
    | pos => change z.toNat ≤ _; omega
    | neg => change (-z).toNat ≤ _; omega
    | base => exact Nat.pow_le_pow_right (by decide) hb
    | requested => exact Nat.pow_le_pow_right (by decide) hk
    | _ => exact Nat.zero_le _
  rw [read,tick_eq program h]

theorem side_value (z : ℤ) (b k : ℕ) :
    step program (address z b k) .side =
      min (max (2^b) z.toNat) (2^b*2^k)*2^k / 2^b := by
  let a := 2^b+(z.toNat-2^b)
  have hm : a = max (2^b) z.toNat := by unfold a; omega
  have hn : a-(a-2^b*2^k) = min (max (2^b) z.toNat) (2^b*2^k) := by rw [← hm]; omega
  rw [← hn]
  rfl

theorem costs (w : ℕ) :
    instructions program 1 ≤ factor program ∧ storage program w ≤ factor program * (w+1) := by
  simpa only [mul_one] using Machine.costs program 1 w

end CoulombDynamics.Uniform.Reading.Reader
