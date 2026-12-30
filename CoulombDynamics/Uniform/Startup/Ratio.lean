module

public import CoulombDynamics.Uniform.Startup.Doubling

/-!
# Fixed integer circuit for the startup ratio
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Uniform.Startup

open Machine

namespace Ratio

inductive Reg
  | electrons | cutoff | timePos | timeNeg | code | scale | answer
  deriving DecidableEq, Fintype

def den : Expr Reg := .binary .sub (.get .code) (.lit 1)

def side : Expr Reg := .binary .add (.binary .mul (.lit 2) (.get .cutoff)) (.lit 1)

def ticks : Expr Reg :=
  .binary .sub (.binary .add (.get .timePos) (.lit 1)) (.get .timeNeg)

def volume : Expr Reg := .binary .mul (.binary .mul side side) side

def product : Expr Reg :=
  .binary .mul (.binary .mul (.binary .mul (.get .electrons) volume)
    (.binary .add (.lit 1) ticks)) (.get .scale)

def num : Expr Reg := .binary .add (.binary .mul (.lit 4) den) product

def program : Reg → Expr Reg
  | .answer => .binary .div (.binary .sub (.binary .add num den) (.lit 1)) den
  | j => .get j

def seed (n m r : ℕ) (t z : ℤ) : Reg → ℕ
  | .electrons => n
  | .cutoff => m
  | .timePos => t.toNat
  | .timeNeg => (-t).toNat
  | .code => z.toNat
  | .scale => r
  | .answer => 0

def ratio (n m b : ℕ) (t z : ℤ) :=
  (sizeNumerator n m b t z + toleranceCode z - 1) / toleranceCode z

theorem computed (n m b : ℕ) (t z : ℤ) :
    step program (seed n m (2^b) t z) .answer = ratio n m b t z := by
  have hd : z.toNat - 1 = toleranceCode z := by unfold toleranceCode; omega
  have ht : t.toNat + 1 - (-t).toNat = timeCode t := by unfold timeCode; omega
  have hp : (2*m+1)^3 = (2*m+1)*(2*m+1)*(2*m+1) := by ring
  simp only [step,program,num,product,volume,side,ticks,den,Expr.eval,Op.eval,
    seed,ratio,sizeNumerator,Model.modes,hp,hd,ht]

def eval (n m b w : ℕ) (t z : ℤ) :=
  let r := Doubling.run 0 w b .power
  tick program (Machine.width program w) (seed n m r t z) .answer

theorem outputs {n m b w : ℕ} {t z : ℤ} (hn : n ≤ 2^w) (hm : m ≤ 2^w)
    (hb : b ≤ w) (ht : t.natAbs ≤ 2^w) (hz : z.natAbs ≤ 2^w) :
    eval n m b w t z = ratio n m b t z := by
  have hs : ∀ j, seed n m (2^b) t z j ≤ 2^w := by
    have hp : (2:ℕ)^b ≤ 2^w := Nat.pow_le_pow_right (by decide) hb
    intro j
    cases j <;> simp only [seed] <;> omega
  unfold eval
  rw [Doubling.values (Nat.zero_le _) hb]
  change tick program _ (seed n m (2^b) t z) .answer = _
  rw [tick_eq _ hs,computed]

end Ratio

end CoulombDynamics.Uniform.Startup
