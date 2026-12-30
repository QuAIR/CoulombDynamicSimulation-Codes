module

public import CoulombDynamics.Workspace.Multiply

/-!
# Sign-magnitude integers

Negative zero is allowed as an intermediate word. Observations and
arithmetic depend only on the represented integer.
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace

open Execution

abbrev Signed (w : ℕ) := Unit ⊕ Fin w
abbrev SignedPair (w : ℕ) := Signed w ⊕ Signed w

variable {w : ℕ}

def signWord (b : Bit) (x : Word w) : Bits (Signed w) := Sum.elim (fun _ => b) x

def sign (x : Bits (Signed w)) : Bit := x (.inl ())
def magnitude (x : Bits (Signed w)) : Word w := x ∘ Sum.inr

def polarity (s : Bit) (a : ℕ) : ℤ := if s = 1 then -(a:ℤ) else (a:ℤ)

def signedValue (x : Bits (Signed w)) : ℤ := polarity (sign x) (value (magnitude x))

def signedDigits (w : ℕ) (z : ℤ) : Bits (Signed w) :=
  signWord (if z < 0 then 1 else 0) (digits w z.natAbs)

@[simp] theorem sign_signWord (s : Bit) (x : Word w) : sign (signWord s x) = s := rfl
@[simp] theorem magnitude_signWord (s : Bit) (x : Word w) : magnitude (signWord s x) = x := rfl

@[simp] theorem signWord_eta (x : Bits (Signed w)) : signWord (sign x) (magnitude x) = x := by
  funext j
  cases j <;> rfl

@[simp] theorem signedValue_signWord (s : Bit) (x : Word w) :
    signedValue (signWord s x) = polarity s (value x) := rfl

@[simp] theorem natAbs_polarity (s : Bit) (a : ℕ) : (polarity s a).natAbs = a := by
  unfold polarity
  split <;> simp

@[simp] theorem natAbs_signedValue (x : Bits (Signed w)) :
    (signedValue x).natAbs = value (magnitude x) := natAbs_polarity _ _

theorem signedValue_bound (x : Bits (Signed w)) : (signedValue x).natAbs < 2^w := by
  rw [natAbs_signedValue]
  exact value_lt _

theorem signedValue_signedDigits {z : ℤ} (h : z.natAbs < 2^w) :
    signedValue (signedDigits w z) = z := by
  rw [signedDigits, signedValue_signWord, value_digits, Nat.mod_eq_of_lt h]
  by_cases ht : z < 0
  · simp [polarity, ht, abs_of_neg ht]
  · simp [polarity, ht, abs_of_nonneg (le_of_not_gt ht)]

theorem polarity_neg (s : Bit) (a : ℕ) : polarity (s+1) a = -polarity s a := by
  fin_cases s <;> simp [polarity]

theorem polarity_mul (s t : Bit) (a b : ℕ) :
    polarity (s+t) (a*b) = polarity s a * polarity t b := by
  fin_cases s <;> fin_cases t <;> simp [polarity]

namespace Network
variable {I : Type} [Fintype I] [DecidableEq I]

def chooseWord (b : Network I Unit) (p q : Network I (Fin w)) : Network I (Fin w) :=
  (b.fork (p.fork q)).thenNet (select (.inl ()) (Sum.inr ∘ Sum.inl) (Sum.inr ∘ Sum.inr))

@[simp] theorem run_chooseWord (b : Network I Unit) (p q : Network I (Fin w)) (x : Bits I) :
    (chooseWord b p q).run x = if b.run x () = 1 then p.run x else q.run x := by
  rw [chooseWord, run_thenNet, run_fork, run_fork, run_select]
  rfl

theorem size_chooseWord (b : Network I Unit) (p q : Network I (Fin w)) :
    (chooseWord b p q).size ≤ b.size + p.size + q.size + w^2 + 22*w + 1 := by
  simp only [chooseWord, size_thenNet, size_fork, Fintype.card_sum, Fintype.card_fin,
    Fintype.card_unit]
  have := size_select (I:=Unit ⊕ Pair w) (.inl ()) (Sum.inr ∘ Sum.inl : Fin w → _)
    (Sum.inr ∘ Sum.inr)
  nlinarith

def signedNeg (w : ℕ) : Network (Signed w) (Signed w) :=
  (bit (.inl ())).negate.fork (route Sum.inr)

@[simp] theorem signedValue_neg (x : Bits (Signed w)) :
    signedValue ((signedNeg w).run x) = -signedValue x :=
  polarity_neg _ _

@[simp] theorem size_signedNeg (w : ℕ) : (signedNeg w).size = 6+w := by simp [signedNeg]

def absPair (w : ℕ) : Network (SignedPair w) (Pair w) :=
  route (Sum.elim (Sum.inl ∘ Sum.inr) (Sum.inr ∘ Sum.inr))

theorem run_absPair (x y : Bits (Signed w)) :
    (absPair w).run (Sum.elim x y) = Sum.elim (magnitude x) (magnitude y) := by
  funext i
  cases i <;> rfl

@[simp] theorem size_absPair (w : ℕ) : (absPair w).size = w+w := by simp [absPair]

def signsDiffer (w : ℕ) : Network (SignedPair w) Unit :=
  (bit (.inl (.inl ()))).plus (bit (.inr (.inl ())))

@[simp] theorem run_signsDiffer (x y : Bits (Signed w)) :
    (signsDiffer w).run (Sum.elim x y) () = sign x + sign y := rfl

@[simp] theorem size_signsDiffer (w : ℕ) : (signsDiffer w).size = 6 := by simp [signsDiffer]

def signedMul (w : ℕ) : Network (SignedPair w) (Signed w) :=
  (signsDiffer w).fork ((absPair w).thenNet (mul w))

theorem signedValue_mul (x y : Bits (Signed w))
    (h : (signedValue x * signedValue y).natAbs < 2^w) :
    signedValue ((signedMul w).run (Sum.elim x y)) = signedValue x * signedValue y := by
  rw [Int.natAbs_mul, natAbs_signedValue, natAbs_signedValue] at h
  rw [signedMul, run_fork, run_thenNet, run_absPair]
  change polarity (sign x + sign y)
    (value ((mul w).run (Sum.elim (magnitude x) (magnitude y)))) = _
  rw [value_mul, Nat.mod_eq_of_lt h, polarity_mul]
  rfl

theorem size_signedMul (w : ℕ) :
    (signedMul w).size ≤ 13*w^3 + 81*w^2 + 25*w + 6 := by
  simp [signedMul]
  have := size_mul w
  omega

end Network

end CoulombDynamics.Workspace
