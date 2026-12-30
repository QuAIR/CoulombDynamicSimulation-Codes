module

public import CoulombDynamics.Workspace.Divide

/-!
# Exact natural arithmetic on bounded row words

Overflow and nonzero-divisor checks are kept at each use of an
operation. The gates still define a reversible circuit on all words.
-/

@[expose] public section

noncomputable section

namespace CoulombDynamics.Partition.Natural

open Workspace Workspace.Network Execution

variable {I : Type} [Fintype I] [DecidableEq I] {w u a b : ℕ}

abbrev WordNet (I : Type) [Fintype I] [DecidableEq I] (w : ℕ) := Network I (Fin w)

def literal (I : Type) [Fintype I] [DecidableEq I] (w a : ℕ) : WordNet I w :=
  constant I (digits w a)

def resizeTo (u : ℕ) (p : WordNet I w) : WordNet I u := p.thenNet (resize w u)

def sum (p q : WordNet I w) := (p.fork q).thenNet (Network.add w)
def product (p q : WordNet I w) := (p.fork q).thenNet (Network.mul w)
def minus (p q : WordNet I w) := (p.fork q).thenNet (Network.sub w)
def quotient (p q : WordNet I w) := (p.fork q).thenNet (Network.div w)
def remainder (p q : WordNet I w) := (p.fork q).thenNet (Network.rem w)
def leq (p q : WordNet I w) := (q.fork p).thenNet (Network.ge w)
def less (p q : WordNet I w) := (leq q p).negate
def eqv (p q : WordNet I w) := (p.fork q).thenNet (Network.equal w)

def Reads (x : Bits I) (p : WordNet I w) (a : ℕ) : Prop := value (p.run x) = a

namespace Reads

variable {x : Bits I} {p q : WordNet I w}

theorem lt (h : Reads x p a) : a < 2^w := (show value (p.run x) = a from h) ▸ value_lt _

theorem eq (h : Reads x p a) : p.run x = digits w a :=
  (digits_value _).symm.trans (congrArg _ h)

theorem of_eq (h : p.run x = digits w a) (ha : a < 2^w) : Reads x p a := by
  rw [Reads,h,value_digits,Nat.mod_eq_of_lt ha]

theorem fixed (x : Bits I) (ha : a < 2^w) : Reads x (literal I w a) a := of_eq rfl ha

theorem resize (h : Reads x p a) (ha : a < 2^u) : Reads x (resizeTo u p) a := by
  apply of_eq _ ha
  exact (run_resize _ _).trans (congrArg _ h)

theorem widen (h : Reads x p a) (hu : w ≤ u) : Reads x (resizeTo u p) a :=
  h.resize (h.lt.trans_le (Nat.pow_le_pow_right (by decide) hu))

theorem plus (h : Reads x p a) (g : Reads x q b) (hc : a + b < 2^w) :
    Reads x (sum p q) (a+b) := by
  apply of_eq _ hc
  exact (run_add _ _).trans (congrArg _ (congrArg₂ Nat.add h g))

theorem mul (h : Reads x p a) (g : Reads x q b) (hc : a * b < 2^w) :
    Reads x (product p q) (a*b) := by
  apply of_eq _ hc
  exact (run_mul _ _).trans (congrArg _ (congrArg₂ Nat.mul h g))

theorem sub (h : Reads x p a) (g : Reads x q b) (hc : b ≤ a) :
    Reads x (minus p q) (a-b) := by
  unfold Reads at *
  rw [minus,run_thenNet,run_fork,value_sub_of_le _ _ (by rw [h,g]; exact hc),h,g]

theorem div (h : Reads x p a) (g : Reads x q b) (hb : 0 < b) :
    Reads x (quotient p q) (a/b) := by
  unfold Reads at *
  rw [quotient,run_thenNet,run_fork,value_div _ _ (by rw [g]; exact hb),h,g]

theorem mod (h : Reads x p a) (g : Reads x q b) (hb : 0 < b) :
    Reads x (remainder p q) (a%b) := by
  unfold Reads at *
  rw [remainder,run_thenNet,run_fork,value_rem _ _ (by rw [g]; exact hb),h,g]

theorem le (h : Reads x p a) (g : Reads x q b) :
    (leq p q).run x () = 1 ↔ a ≤ b := by
  unfold Reads at *
  rw [leq,run_thenNet,run_fork,run_ge,h,g]
  split <;> simp_all

theorem less_iff (h : Reads x p a) (g : Reads x q b) :
    (less p q).run x () = 1 ↔ a < b := by
  unfold Reads at *
  rw [less,run_negate,leq,run_thenNet,run_fork,run_ge,h,g]
  split
  · rename_i hb
    exact iff_of_false (by decide) (not_lt_of_ge hb)
  · rename_i hb
    exact iff_of_true (by decide) (lt_of_not_ge hb)

theorem eqv_iff (h : Reads x p a) (g : Reads x q b) :
    (eqv p q).run x () = 1 ↔ a = b := by
  unfold Reads at *
  rw [eqv,run_thenNet,run_fork,run_equal, ← h, ← g, (value_injective w).eq_iff]
  split <;> simp_all

end Reads

theorem bit_and (a b : Bit) : a * b = 1 ↔ a = 1 ∧ b = 1 := by
  fin_cases a <;> fin_cases b <;> decide

theorem bit_not (a : Bit) : a + 1 = 1 ↔ a ≠ 1 := by fin_cases a <;> decide

theorem bit_eq (a b : Bit) : a = b ↔ (a = 1 ↔ b = 1) := by
  fin_cases a <;> fin_cases b <;> decide

end CoulombDynamics.Partition.Natural
