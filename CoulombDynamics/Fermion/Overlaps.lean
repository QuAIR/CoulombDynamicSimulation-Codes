module

public import CoulombDynamics.Fermion.Box

/-!
# Counting transfers with large direct overlaps

For width `4*r` we use `r^3` distinct nonzero transfers. For each one,
an explicit injection supplies at least `r^3` pairs in each overlap.
-/

@[expose] public section

noncomputable section

open Finset
open CoulombDynamics.Model (Parameters Momentum Record Lattice idx weight)

namespace CoulombDynamics.Fermion

variable {m g W r : ℕ} {o u v : Lattice}

theorem hits_card_le (ho : Inside m W o) (hu : Inside m W u)
    (s : Fin g) (w : Lattice)
    (hin : ∀ a : Grid r, ∀ i, u i ≤ location w a i ∧ location w a i < u i + W)
    (hout : ∀ a : Grid r, ∀ i, o i ≤ (location w a + v) i ∧ (location w a + v) i < o i + W) :
    r ^ 3 ≤ (hits v (box m s o W) (box m s u W)).card := by
  rw [← grid_card, ← Finset.card_univ]
  refine Finset.card_le_card_of_injOn
    (fun a => ((encode m (location w a + v), s), (encode m (location w a), s))) ?_ ?_
  · intro a _
    exact mem_hits.mpr ⟨⟨ho.encode_mem _ (hout a), hu.encode_mem _ (hin a)⟩, rfl,
      by rw [ho.idx_encode (hout a), hu.idx_encode (hin a)]⟩
  · intro a _ b _ he
    apply location_injective w
    have h := congrArg (fun x : Record m g × Record m g => idx x.2.1) he
    change idx (encode m _) = idx (encode m _) at h
    rwa [hu.idx_encode (hin a), hu.idx_encode (hin b)] at h

/-- A cube of longitudinally negative transfers. -/
def goodShift (a : Grid r) (i : Fin 3) : ℤ :=
  if i = 0 then -(2 * (r : ℤ) + (a i).val) else (a i).val

theorem goodShift_injective : Function.Injective (@goodShift r) := by
  intro a b h
  funext i
  have he := congrFun h i
  unfold goodShift at he
  apply Fin.ext
  split at he <;> omega

theorem goodShift_bounds (a : Grid r) (i : Fin 3) :
    -(3 * (r : ℤ)) ≤ goodShift a i ∧ goodShift a i ≤ 3 * (r : ℤ) := by
  have := (a i).isLt
  unfold goodShift
  split <;> omega

theorem goodShift_ne (a : Grid r) : goodShift a ≠ 0 := by
  intro h
  have he := congrFun h 0
  simp only [goodShift, ite_true, Pi.zero_apply] at he
  have := (a 0).isLt
  omega

theorem goodShift_sq (a : Grid r) : Model.sq (goodShift a) ≤ ((4 * r : ℕ) : ℝ) ^ 2 := by
  have h₀ : -(3 * (r : ℝ)) ≤ goodShift a 0 ∧ (goodShift a 0 : ℝ) ≤ 3 * r := by
    exact_mod_cast goodShift_bounds a 0
  have h₁ : 0 ≤ (goodShift a 1 : ℝ) ∧ (goodShift a 1 : ℝ) ≤ r := by
    simp only [goodShift, show (1 : Fin 3) ≠ 0 by decide, ite_false, Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (a 1).isLt.le⟩
  have h₂ : 0 ≤ (goodShift a 2 : ℝ) ∧ (goodShift a 2 : ℝ) ≤ r := by
    simp only [goodShift, show (2 : Fin 3) ≠ 0 by decide, ite_false, Int.cast_natCast]
    exact ⟨Nat.cast_nonneg _, by exact_mod_cast (a 2).isLt.le⟩
  rw [Model.sq, Fin.sum_univ_three]
  push_cast
  nlinarith [sq_le_sq' h₀.1 h₀.2, pow_le_pow_left₀ h₁.1 h₁.2 2, pow_le_pow_left₀ h₂.1 h₂.2 2]

theorem goodShift_weight (p : Parameters) (a : Grid r) :
    1 / (4 * p.side * ((4 * r : ℕ) : ℝ) ^ 2) ≤ weight p (goodShift a) := by
  have := p.side_pos
  rw [weight, ite_eq_right (goodShift_ne a)]
  apply one_div_le_one_div_of_le (by have := Model.sq_pos (goodShift_ne a); positivity)
  gcongr
  · exact Model.sq_nonneg _
  · exact Real.pi_lt_four.le
  exact goodShift_sq a

theorem goodShift_encode (hm : 4 * r ≤ m) (a : Grid r) :
    idx (encode (2*m) (goodShift a)) = goodShift a := by
  apply idx_encode
  intro i
  have := goodShift_bounds a i
  omega

theorem adjacent_hits (ho : Inside m (4*r) o)
    (hu : Inside m (4*r) (adjacent o (4*r))) (s : Fin g) (a : Grid r) :
    r ^ 3 ≤ (hits (goodShift a) (box m s o (4*r))
      (box m s (adjacent o (4*r)) (4*r))).card := by
  apply hits_card_le ho hu _ (adjacent o (4*r))
  · intro b i
    have := (b i).isLt
    unfold location
    omega
  intro b i
  have := (a i).isLt
  have := (b i).isLt
  simp only [location, adjacent, Pi.add_apply, goodShift]
  split <;> omega

theorem diagonal_hits (ho : Inside m (4*r) o) (s : Fin g) (a : Grid r) :
    r ^ 3 ≤ (hits (-goodShift a) (box m s o (4*r)) (box m s o (4*r))).card := by
  apply hits_card_le ho ho _ (fun i => o i + if i = 0 then 0 else r)
  · intro b i
    have := (b i).isLt
    simp only [location]
    split <;> omega
  intro b i
  have := (a i).isLt
  have := (b i).isLt
  simp only [location, Pi.add_apply, Pi.neg_apply, goodShift]
  split <;> omega

end CoulombDynamics.Fermion
