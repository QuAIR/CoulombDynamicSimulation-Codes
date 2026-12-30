module

public import CoulombDynamics.Workspace.Signed

/-!
# Signed addition and subtraction with explicit range hypotheses
-/

@[expose] public section
noncomputable section
namespace CoulombDynamics.Workspace.Network

open Execution

variable {w : ℕ}

def absGe (w : ℕ) : Network (SignedPair w) Unit := (absPair w).thenNet (ge w)

def absDiff (w : ℕ) : Network (SignedPair w) (Fin w) :=
  let diff := (absPair w).thenNet (sub w)
  chooseWord (absGe w) diff ((route (Equiv.sumComm _ _)).thenNet diff)

def signedAdd (w : ℕ) : Network (SignedPair w) (Signed w) :=
  let s := chooseBit (absGe w) (bit (.inl (.inl ()))) (bit (.inr (.inl ())))
  let a := chooseWord (signsDiffer w) (absDiff w) ((absPair w).thenNet (add w))
  s.fork a

theorem run_absGe (x y : Bits (Signed w)) :
    (absGe w).run (Sum.elim x y) () =
      if value (magnitude y) ≤ value (magnitude x) then 1 else 0 := by
  rw [absGe, run_thenNet, run_absPair, run_ge]

theorem value_absDiff (x y : Bits (Signed w)) :
    value ((absDiff w).run (Sum.elim x y)) =
      if value (magnitude y) ≤ value (magnitude x)
      then value (magnitude x) - value (magnitude y)
      else value (magnitude y) - value (magnitude x) := by
  have he : Sum.elim x y ∘ (Equiv.sumComm _ _) = Sum.elim y x := by
    funext i
    cases i <;> rfl
  simp only [absDiff, run_chooseWord, run_absGe, run_thenNet, run_route, he, run_absPair]
  split
  · rename_i h
    simp [value_sub_of_le _ _ h]
  · rename_i h
    simp [value_sub_of_le _ _ (le_of_lt (lt_of_not_ge h))]

theorem polarity_sum (s t : Bit) (a b : ℕ)
    (h : (polarity s a + polarity t b).natAbs < 2^w) :
    polarity (if b ≤ a then s else t)
      (if s+t = 1 then (if b ≤ a then a-b else b-a) else (a+b)%2^w) =
      polarity s a + polarity t b := by
  fin_cases s <;> fin_cases t <;> simp [polarity] at h ⊢
  · have he : a+b < 2^w := by omega
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast he)]
  · split_ifs <;> omega
  · split_ifs <;> omega
  · have he : a+b < 2^w := by omega
    rw [Int.emod_eq_of_lt (by omega) (by exact_mod_cast he)]
    omega

theorem signedValue_add (x y : Bits (Signed w))
    (h : (signedValue x + signedValue y).natAbs < 2^w) :
    signedValue ((signedAdd w).run (Sum.elim x y)) = signedValue x + signedValue y := by
  let s := chooseBit (absGe w) (bit (.inl (.inl ()))) (bit (.inr (.inl ())))
  let a := chooseWord (signsDiffer w) (absDiff w) ((absPair w).thenNet (add w))
  have hs : s.run (Sum.elim x y) () =
      if value (magnitude y) ≤ value (magnitude x) then sign x else sign y := by
    unfold s
    rw [run_chooseBit, run_absGe, run_bit, run_bit]
    split <;> simp [sign]
  change polarity (s.run (Sum.elim x y) ()) (value (a.run (Sum.elim x y))) = _
  unfold a
  rw [hs, run_chooseWord, run_signsDiffer, run_thenNet, run_absPair, apply_ite value,
    value_absDiff, value_add]
  exact polarity_sum _ _ _ _ h

def signedSub (w : ℕ) : Network (SignedPair w) (Signed w) :=
  ((route Sum.inl).fork ((route Sum.inr).thenNet (signedNeg w))).thenNet (signedAdd w)

theorem signedValue_sub (x y : Bits (Signed w))
    (h : (signedValue x - signedValue y).natAbs < 2^w) :
    signedValue ((signedSub w).run (Sum.elim x y)) = signedValue x - signedValue y := by
  rw [sub_eq_add_neg] at h ⊢
  change signedValue ((signedAdd w).run (Sum.elim x ((signedNeg w).run y))) = _
  rw [signedValue_add, signedValue_neg]
  rwa [signedValue_neg]

theorem size_absGe (w : ℕ) : (absGe w).size ≤ 13*w^2 + 76*w + 7 := by
  simp [absGe]
  have := size_ge w
  omega

theorem size_absDiff (w : ℕ) : (absDiff w).size ≤ 40*w^2 + 256*w + 24 := by
  unfold absDiff
  apply le_trans (size_chooseWord _ _ _)
  simp only [size_thenNet, size_route, size_absPair, Signed, SignedPair, Pair,
    Fintype.card_sum, Fintype.card_unit, Fintype.card_fin]
  have := size_absGe w
  have := size_sub w
  omega

theorem size_signedAdd (w : ℕ) : (signedAdd w).size ≤ 66*w^2 + 420*w + 63 := by
  simp only [signedAdd, size_fork, size_chooseBit, size_bit]
  apply le_trans (Nat.add_le_add_left (size_chooseWord _ _ _) _)
  simp only [size_thenNet, size_absPair, size_signsDiffer, Fintype.card_sum, Fintype.card_fin]
  have := size_absGe w
  have := size_absDiff w
  have := size_add w
  omega

theorem size_signedSub (w : ℕ) : (signedSub w).size ≤ 66*w^2 + 426*w + 74 := by
  simp [signedSub]
  have := size_signedAdd w
  omega

end CoulombDynamics.Workspace.Network
