module

public import CoulombDynamics.Uniform.Stream.FieldAccess
public import CoulombDynamics.Uniform.MachineCost

/-!
# Register selection of the binary field

Start with a one-bit field and square its order while it is too small.
The fourth register doubles the digit count at the same time. Both
parameters of the coefficient generator are therefore machine outputs.
No logarithm or variable exponent occurs in the update rule.
-/

@[expose] public section
namespace CoulombDynamics.Uniform.Field.Selection

open Execution Machine CoulombDynamics.Partition Partition.Seed
set_option autoImplicit false

inductive Reg
  | target | level | bits | order
  deriving DecidableEq, Fintype

def test : Expr Reg := .binary .lt (.get .order) (.get .target)

def program : Reg → Expr Reg
  | .target => .get .target
  | .level => .select test (.binary .add (.get .level) (.lit 1)) (.get .level)
  | .bits => .select test (.binary .add (.get .bits) (.get .bits)) (.get .bits)
  | .order => .select test (.binary .mul (.get .order) (.get .order)) (.get .order)

def initial (R : ℕ) : Reg → ℕ
  | .target => R
  | .level => 0
  | .bits => 1
  | .order => 2

def fuel (H : ℕ) := 22*H

def run (H R : ℕ) :=
  (tick program (Machine.width program (fuel H)))^[fuel H] (initial R)

/-- The invariant includes the size of the current field. -/
def state (R j : ℕ) : Reg → ℕ
  | .target => R
  | .level => j
  | .bits => 2^j
  | .order => 2^(2^j)

variable {R j H k N Q P w : ℕ}

theorem advance (h : 2^(2^j) < R) :
    Machine.step program (state R j) = state R (j+1) := by
  have he : 2^(j+1) = 2^j + 2^j := by rw [pow_succ,mul_two]
  have hs : 2^(2^j + 2^j) = 2^(2^j) * 2^(2^j) := pow_add _ _ _
  have htest : ¬ (if 2^(2^j) < R then 1 else 0) = (0:ℕ) := by
    rw [ite_eq_left h]
    decide
  funext i
  cases i with
  | target => rfl
  | level => exact ite_eq_right htest
  | bits => exact (ite_eq_right htest).trans he.symm
  | order => exact (ite_eq_right htest).trans ((congrArg (fun l : ℕ => (2:ℕ)^l) he).trans hs).symm

theorem steady (h : R ≤ 2^(2^j)) :
    Machine.step program (state R j) = state R j := by
  have htest :  (if 2^(2^j) < R then 1 else 0) = (0:ℕ) := by
    rw [ite_eq_right (not_lt.mpr h)]
  funext i
  cases i with
  | target => rfl
  | level => exact ite_eq_left htest
  | bits => exact ite_eq_left htest
  | order => exact ite_eq_left htest

theorem invariant (R l : ℕ) :
    (Machine.step program)^[l] (initial R) = state R (min l (height R)) := by
  induction l with
  | zero =>
    rw [min_eq_left (Nat.zero_le (height R))]
    funext i
    cases i <;> rfl
  | succ l ih =>
    rw [Function.iterate_succ_apply',ih]
    by_cases h : l < height R
    · have hl : l+1 ≤ height R := h
      rw [min_eq_left h.le,min_eq_left hl]
      apply advance
      exact lt_of_not_ge (fun hc => (not_le_of_gt h)
        (Nat.clog_le_of_le_pow (Nat.clog_le_of_le_pow hc)))
    · have hu := Nat.le_of_not_gt h
      rw [min_eq_right hu,min_eq_right (hu.trans (Nat.le_succ _))]
      apply steady
      have hx := chosen_large R
      rwa [chosen,BinaryField.tower_digits] at hx

theorem controlled (hd : (chosen R).digits ≤ digitLimit H) :
    Machine.Bounded program (initial R) (fuel H) (fuel H) := by
  intro l _ i
  rw [invariant]
  have hu : (chosen R).digits = 2^height R := BinaryField.tower_digits _
  have hw : 2^(min l (height R)) ≤ fuel H :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (min_le_right l (height R))).trans (hu.symm.le.trans hd)
  have hp : fuel H ≤ 2^fuel H := Nat.lt_two_pow_self.le
  cases i with
  | target => exact (chosen_large R).trans (Nat.pow_le_pow_right (by decide) hd)
  | level => exact Nat.lt_two_pow_self.le.trans (hw.trans hp)
  | bits => exact hw.trans hp
  | order => exact Nat.pow_le_pow_right (by decide) hw

theorem output (hd : (chosen R).digits ≤ digitLimit H) :
    run H R .level = height R ∧ run H R .bits = (chosen R).digits ∧
      run H R .order = 2^(chosen R).digits := by
  have hu : (chosen R).digits = 2^height R := BinaryField.tower_digits _
  have hl : height R ≤ fuel H := Nat.lt_two_pow_self.le.trans (hu.symm.le.trans hd)
  rw [run,(controlled hd).execute le_rfl,invariant,min_eq_right hl]
  exact ⟨rfl,hu.symm,congrArg (fun x : ℕ => 2^x) hu.symm⟩

/-- The word stack and both register banks fit throughout a tick,
including prefixes in an unused branch of the selector. -/
theorem stack_prefix (H R l : ℕ) (i : Reg) (j : ℕ) :
    let B := Machine.width program (fuel H)
    let x := (tick program B)^[l] (initial R)
    let s := stack x B [] ((program i).emit.take j)
    Machine.Fits B s ∧ (2*Fintype.card Reg+s.length)*B ≤ storage program (fuel H) :=
  Machine.peak program (fuel H)
    ((tick program (Machine.width program (fuel H)))^[l] (initial R)) i j

def mask (H R i j m : ℕ) : Fin 2 :=
  let a := run H R
  bitAt (a .level) (a .bits) i j m

theorem mask_eq (hd : (chosen R).digits ≤ digitLimit H) (i j m : Fin (chosen R).digits) :
    mask H R i.val j.val m.val = (chosen R).entry i j m := by
  dsimp only [mask]
  rw [(output hd).1,(output hd).2.1]
  exact mask_exact R i j m

noncomputable section

open Workspace

/-- A site circuit indexed directly by the output level. -/
def atLevel (j k b : ℕ) :
    Network ((BinaryField.tower j).Input k) (Fin (BinaryField.tower j).digits) :=
  (evaluator (I:=(BinaryField.tower j).Input k) (k:=k) j
    Sum.inl (fun i m => .inr (i,m))).thenNet (Seed.radix (BinaryField.tower j).digits b)

theorem atLevel_eq (hd : (chosen R).digits ≤ digitLimit H) (k b : ℕ) :
    HEq (atLevel (run H R .level) k b) ((chosen R).site k b) := by
  rw [(output hd).1]
  change HEq (siteFromTape R k b) ((chosen R).site k b)
  rw [siteFromTape_eq]

def charge (H : ℕ) :=
  instructions program (fuel H) + storage program (fuel H)

def rate : Overhead :=
  let c := Overhead.const (Machine.factor program)
  c*digitLimit + c*(digitLimit+1)

def completeRate := rate + tableLimit + netLimit

theorem charge_le (H : ℕ) : charge H ≤ rate H := by
  obtain ⟨ht,hs⟩ := Machine.costs program (fuel H) (fuel H)
  exact Nat.add_le_add ht hs

structure Selected (R k H : ℕ) : Prop where
  meter : Measured R k H
  bounded : Machine.Bounded program (initial R) (fuel H) (fuel H)
  parameters : run H R .level = height R ∧ run H R .bits = (chosen R).digits ∧
    run H R .order = 2^(chosen R).digits
  masks : ∀ i j m : Fin (chosen R).digits,
    mask H R i.val j.val m.val = (chosen R).entry i j m
  physical : ∀ b, HEq (atLevel (run H R .level) k b) ((chosen R).site k b)
  total : ∀ b, charge H + tableCharge R + (atLevel (run H R .level) k b).size ≤ completeRate H

theorem certify (h : Measured R k H) : Selected R k H := by
  refine ⟨h,controlled h.digits,output h.digits,mask_eq h.digits,atLevel_eq h.digits k,?_⟩
  intro b
  rw [(output h.digits).1]
  exact Nat.add_le_add (Nat.add_le_add (charge_le H) h.charge) (h.network b)

theorem inner (a : Window.Dispatch.Costs.Room N Q P w H) :
    Selected (innerSize N Q) (2*Q*P) H :=
  certify (measured_inner a)

theorem outer (hQ : 1 ≤ Q) (hp : P ≤ Q+1) :
    Selected (outerSize Q) (2*Q*P) Q :=
  certify (measured_outer hQ hp)

/-- The capacity and width certificate of a physical driver suffices for
both field choices, without a new input bound. -/
theorem both (a : Window.Dispatch.Costs.Room N Q P w H) :
    Selected (innerSize N Q) (2*Q*P) H ∧ Selected (outerSize Q) (2*Q*P) Q :=
  ⟨inner a,outer ((by decide : 1 ≤ 4).trans a.four) a.samples⟩

/-- Even if the selector is rerun for each charged table, the resulting
tariff is the old polynomial multiplied by a fixed linear polynomial. -/
theorem repeated {p : Overhead} {n c : ℕ} (hn : n*tableCharge R ≤ c) (hc : c ≤ p H) :
    c + n*charge H ≤ (p * (1+rate)) H := by
  have ht : 0 < tableCharge R := by
    let d := (chosen R).digits
    change 0 < ticks R + (d^3 + 3*(d+1) + Tape.space d)
    omega
  have hu := ((Nat.le_mul_of_pos_right n ht).trans hn).trans hc
  change _ ≤ p H * (1+rate H)
  rw [Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add hc (Nat.mul_le_mul hu (charge_le H))

open Partition.ColorWord

theorem inner_pass (a : Window.Dispatch.Costs.Room N Q P w H) :
    let n := (maxColors Q+1)*(innerCount Q*(2*Q*P+1))
    Inner.passCharge N Q P w + n*charge H ≤ (Inner.passRate*(1+rate)) H := by
  intro n
  refine repeated (R:=innerSize N Q) (p:=Inner.passRate) ?_ (Inner.pass_le a)
  unfold n Inner.passCharge Inner.rowCharge
  rw [Nat.mul_assoc (maxColors Q+1),Nat.mul_assoc (innerCount Q)]
  exact (Nat.mul_le_mul_left _ (Nat.le_add_right _ _)).trans (Nat.le_add_right _ _)

end
end CoulombDynamics.Uniform.Field.Selection
